module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.CountGeo.Paths
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.CubeOscillationHolder
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.DiscreteScales
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-!
# Hölder representatives from localized oscillation

The Campanato conclusion of AZ (05:371–373), with the localized oscillation
estimate as its input.
-/

public section

open MeasureTheory Homogenization Metric
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem reg_cube_eq_ball (x : Vec d) (l : ℤ) :
    cube x l = ball x ((3 : ℝ) ^ l / 2) := by
  ext y
  rw [mem_cube_iff_norm_sub_lt, mem_ball, dist_eq_norm]

/-- The oscillation control in (05:321) yields the representative, exponent
`7/8`, and centered supremum estimate of (05:323). -/
theorem exists_regularity_representative_of_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Vec d) (l₁ : ℤ),
      let W := cube z (l₁ + 1)
      let H := ball z (14 / 27 * (3 : ℝ) ^ l₁)
      ∀ (u : Vec d → ℝ), MemScalarL2 W u → ∀ {M : ℝ}, 0 ≤ M →
      (∀ x ∈ H, ∀ l ≤ l₁,
        cubeOscillation (cube x l) l u ≤ M * (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16)) →
      ∃ v : Vec d → ℝ, ContinuousOn v H ∧ v =ᵐ[volume.restrict H] u ∧
        (∀ x ∈ H, ∀ y ∈ H, |v x - v y| ≤
          C * M * (3 : ℝ) ^ ((l₁ : ℝ) / 8) * vecNorm (x - y) ^ (7 / 8 : ℝ)) ∧
        ∀ x ∈ H, |v x - volumeAverage (cube z l₁) u| ≤ C * M * (3 : ℝ) ^ l₁ := by
  classical
  let α : ℝ := 7 / 8
  let A := (7 : ℝ) ^ (1 - α) * (clipLocalHolderConstant d α *
    (clipScaleStepConstant d α * (2 : ℝ) ^ α))
  let C := max 1 (A * (28 / 27 : ℝ) ^ α)
  have hα : 0 < α := by norm_num [α]
  have hA : 0 ≤ A := by
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (clipLocalHolderConstant_nonneg d hα)
        (mul_nonneg (clipScaleStepConstant_nonneg d α) (Real.rpow_nonneg (by norm_num) _)))
  have hD : 1 ≤ (28 / 27 : ℝ) ^ α :=
    Real.one_le_rpow (by norm_num) hα.le
  have hAC : A ≤ C := (le_mul_of_one_le_right hA hD).trans (le_max_right _ _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro z l₁ W H u hu M hM hosc
  let a := (3 : ℝ) ^ l₁
  let Rm := 3 * a / 2
  let rt := a / 2
  let r := rt / 3
  have ha : 0 < a := zpow_pos three_pos _
  have hrt : 0 < rt := by dsimp [rt]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₃ : 3 * r ≤ rt := by dsimp [r]; linarith
  have hr' : r ≤ rt := by dsimp [r]; linarith
  have hrt' : rt ≤ Rm := by dsimp [rt, Rm]; linarith only [ha]
  have hW : W = ball z Rm := by
    change cube z (l₁ + 1) = _
    rw [reg_cube_eq_ball, zpow_add_one₀ three_pos.ne']
    exact congrArg (ball z) (by change a * 3 / 2 = 3 * a / 2; ring)
  have hmargin (x : Vec d) (hx : x ∈ H) (ρ : ℝ) (hρ : ρ ≤ rt) : ball x ρ ⊆ ball z Rm := by
    intro y hy
    change dist x z < 14 / 27 * a at hx
    rw [mem_ball] at hy ⊢
    have h := dist_triangle y x z
    dsimp only [rt, Rm] at *
    linarith only [hx, hy, hρ, ha, h]
  have hHS : H ⊆ ball z Rm := by
    intro x hx
    exact hmargin x hx rt le_rfl (mem_ball_self hrt)
  let f := W.indicator u
  have hfu : f =ᵐ[volume.restrict W] u :=
    (ae_restrict_mem (cube_isDomain z (l₁ + 1)).1.measurableSet).mono
      fun _ hy ↦ Set.indicator_of_mem hy _
  have hf : MemLp f 2 (volume.restrict (ball z Rm)) := hW ▸ hu.ae_eq hfu.symm
  let : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.2 (cube_isDomain z (l₁ + 1)).2.1.measure_lt_top.ne
  have hint : LocallyIntegrable f volume :=
    (IntegrableOn.integrable_indicator (hu.integrable one_le_two)
      (cube_isDomain z (l₁ + 1)).1.measurableSet).locallyIntegrable
  let K := (2 : ℝ) ^ α * (M * (3 : ℝ) ^ ((l₁ : ℝ) / 8))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hdec : HasClipTriadicOscillationDecayOn z Rm H rt α K f := by
    intro x hx j
    let l := l₁ - (j : ℤ)
    have hl : l ≤ l₁ := by dsimp [l]; omega
    have hρ : triadicRadius rt j ≤ rt := triadicRadius_le hrt.le _
    have hb : clipBall z Rm x (triadicRadius rt j) = cube x l := by
      rw [show clipBall z Rm x (triadicRadius rt j) = ball x (triadicRadius rt j) from
        Set.inter_eq_left.2 (hmargin x hx _ hρ), reg_cube_eq_ball]
      exact congrArg (ball x) (triadicRadius_half_zpow l₁ j)
    have hsub : cube x l ⊆ W := by
      rw [← hb, hW]
      exact Set.inter_subset_right
    have hfu' := ae_restrict_of_ae_restrict_of_subset hsub hfu
    have hmean : volumeAverage (cube x l) f = volumeAverage (cube x l) u := by
      unfold volumeAverage
      rw [integral_congr_ae hfu']
    have hAE : (fun y ↦ f y - volumeAverage (cube x l) f) =ᵐ[volume.restrict (cube x l)]
        (fun y ↦ u y - volumeAverage (cube x l) u) := by
      filter_upwards [hfu'] with y hy
      rw [hy, hmean]
    rw [hb]
    have heq : normalizedL2On (cube x l) (fun y ↦ f y - volumeAverage (cube x l) f) =
        normalizedL2On (cube x l) (fun y ↦ u y - volumeAverage (cube x l) u) := by
      unfold normalizedL2On
      apply congrArg Real.sqrt
      unfold volumeAverage
      exact congrArg ((volume (cube x l)).toReal⁻¹ * ·)
        (integral_congr_ae (hAE.mono fun _ hy ↦ congrArg (· ^ (2 : ℕ)) hy))
    rw [heq]
    have h := hosc x hx l hl
    have hO : normalizedL2On (cube x l) (fun y ↦ u y - volumeAverage (cube x l) u) ≤
        (3 : ℝ) ^ l * (M * (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16)) := by
      have hh := mul_le_mul_of_nonneg_left h (zpow_nonneg three_pos.le l)
      rw [cubeOscillation, ← mul_assoc, ← zpow_add₀ three_pos.ne', add_neg_cancel, zpow_zero,
        one_mul] at hh
      exact hh
    refine hO.trans ?_
    have he : (l : ℝ) + ((l₁ : ℝ) - l) / 16 ≤ (l₁ : ℝ) / 8 + α * l := by
      dsimp [α]
      linarith only [show (l : ℝ) ≤ l₁ by exact_mod_cast hl]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he
    rw [Real.rpow_add three_pos, Real.rpow_add three_pos] at hpow
    rw [triadicRadius_half_zpow, show l₁ - (j : ℤ) = l from rfl, Real.div_rpow
      (zpow_nonneg three_pos.le _) (by norm_num)]
    dsimp only [K]
    rw [← Real.rpow_intCast, ← Real.rpow_mul three_pos.le]
    have htwo : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
    calc
      _ = M * ((3 : ℝ) ^ (l : ℝ) * (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16)) := by
        rw [Real.rpow_intCast]
        ring
      _ ≤ M * ((3 : ℝ) ^ ((l₁ : ℝ) / 8) * (3 : ℝ) ^ (α * l)) :=
        mul_le_mul_of_nonneg_left hpow hM
      _ = _ := by rw [mul_comm α]; field_simp
  have hcamp := hasClipCampanatoDecayOn_of_triadic hrt hrt' hα.le hK hHS hf hdec
  let v := campanatoRepresentative f r
  have hdiam (x : Vec d) (hx : x ∈ H) (y : Vec d) (hy : y ∈ H) :
      ‖x - y‖ ≤ 28 / 27 * a := by
    have h := norm_sub_le_two_mul_of_mem_ball hx hy
    linarith only [h]
  have hhold := holderSeminormBoundOn_clip_campanatoRepresentative (N := 7) hr hr₃ hrt' hα
    (mul_nonneg (clipScaleStepConstant_nonneg d α) hK) hHS (convex_ball z _) subset_rfl
    (by norm_num) (fun x hx y hy ↦ (hdiam x hx y hy).trans (by dsimp [r, rt]; linarith only [ha]))
    hf hcamp
  have hhold' : HolderSeminormBoundOn H α (A * M * (3 : ℝ) ^ ((l₁ : ℝ) / 8)) v := by
    refine hhold.mono_const ?_
    dsimp only [A, K]
    ring_nf
    rfl
  have hae : v =ᵐ[volume.restrict H] u := by
    have hrep := campanatoRepresentative_ae_eq_of_clip hr hr' hrt' hα hHS hf hcamp hint
    filter_upwards [ae_restrict_of_ae hrep, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxH
    exact (hx hxH).trans (Set.indicator_of_mem (hW.symm ▸ hHS hxH) _)
  refine ⟨v, continuousOn_of_holderBound (L := A * M * (3 : ℝ) ^ ((l₁ : ℝ) / 8)) hα (by positivity) (fun x hx y hy ↦ by
    simpa only [Real.norm_eq_abs] using hhold' x hx y hy), hae, ?_, ?_⟩
  · intro x hx y hy
    rw [← Real.norm_eq_abs]
    refine (hhold' x hx y hy).trans ?_
    gcongr
    · exact Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm _
  · intro x hx
    let Q := cube z l₁
    have hQH : Q ⊆ H := by
      intro y hy
      have h := mem_cube_iff_norm_sub_lt.1 hy
      change dist y z < 14 / 27 * a
      rw [dist_eq_norm]
      linarith only [h, ha]
    have hbound (y : Vec d) (hy : y ∈ Q) : |v x - v y| ≤ C * M * a := by
      have h := hhold' x hx y (hQH hy)
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      have hd := Real.rpow_le_rpow (norm_nonneg _) (hdiam x hx y (hQH hy)) hα.le
      rw [Real.mul_rpow (by norm_num) ha.le] at hd
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
      rw [show a ^ α = (3 : ℝ) ^ ((l₁ : ℝ) * α) by
        dsimp only [a]
        rw [← Real.rpow_intCast, ← Real.rpow_mul three_pos.le]]
      have hh : (3 : ℝ) ^ ((l₁ : ℝ) / 8) * (3 : ℝ) ^ ((l₁ : ℝ) * α) = a := by
        dsimp only [a]
        rw [← Real.rpow_add three_pos, ← Real.rpow_intCast]
        congr 1
        dsimp only [α]
        ring
      rw [show A * M * (3 : ℝ) ^ ((l₁ : ℝ) / 8) *
          ((28 / 27 : ℝ) ^ α * (3 : ℝ) ^ ((l₁ : ℝ) * α)) =
          (A * (28 / 27 : ℝ) ^ α) * M * ((3 : ℝ) ^ ((l₁ : ℝ) / 8) *
            (3 : ℝ) ^ ((l₁ : ℝ) * α)) by ring, hh]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) ha.le
    have hQm := (cube_isDomain z l₁).1.measurableSet
    have hQv : volume Q ≠ ∞ := (cube_isDomain z l₁).2.1.measure_lt_top.ne
    have hQ0 := ENNReal.toReal_pos ((cube_isDomain z l₁).1.measure_pos volume
      (cube_isDomain z l₁).2.2).ne' hQv
    let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQv
    have hQW : Q ⊆ W := hQH.trans (hW.symm ▸ hHS)
    have hInt : IntegrableOn u Q := (hu.mono_measure (Measure.restrict_mono hQW le_rfl)).integrable one_le_two
    have hAE := ae_restrict_of_ae_restrict_of_subset hQH hae
    have hdiff : ∀ᵐ y ∂volume.restrict Q, ‖v x - u y‖ ≤ C * M * a := by
      filter_upwards [hAE, ae_restrict_mem hQm] with y hy hyQ
      rw [← hy, Real.norm_eq_abs]
      exact hbound y hyQ
    have hmean : volumeAverage Q (fun y ↦ v x - u y) = v x - volumeAverage Q u := by
      unfold volumeAverage
      rw [integral_sub (integrable_const _) hInt, integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hQ0.ne', one_mul]
    rw [← hmean, volumeAverage, abs_mul, abs_of_nonneg (inv_nonneg.2 hQ0.le), ← Real.norm_eq_abs]
    have hInt' : Integrable (fun y ↦ v x - u y) (volume.restrict Q) := (integrable_const _).sub hInt
    have hh := (norm_integral_le_integral_norm (f := fun y ↦ v x - u y)
      (μ := volume.restrict Q)).trans (integral_mono_ae hInt'.norm (integrable_const _) hdiff)
    refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.2 hQ0.le)).trans_eq ?_
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hQ0.ne', one_mul]

end AnomalousScaling.Prelim
