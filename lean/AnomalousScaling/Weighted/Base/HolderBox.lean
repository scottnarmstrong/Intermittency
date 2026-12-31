module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.Events
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.CubeOscillationHolder
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.DiscreteScales

/-!
# Hölder readout at the bottom of the tree

The discrete oscillation estimate on lattice cubes gives a Hölder representative
on an interior cube, with a constant uniform up to exponent one
(AZ 08:373 and the proof of Lemma 14.4).
-/

public section

open MeasureTheory Homogenization Metric
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ}

private theorem base_cube_ball (x : Vec d) (l : ℤ) :
    cube x l = ball x ((3 : ℝ) ^ l / 2) := by
  ext y
  rw [mem_cube_iff_norm_sub_lt, mem_ball, dist_eq_norm]

private theorem base_inner_cover {x : Vec d} {j k : ℤ} (hj : j + 1 ≤ k)
    (hx : x ∈ cube (0 : Vec d) k) :
    ∃ v ∈ latticeCubeSet d (j + 1) k,
      cube x j ⊆ cube (triadicLatticePoint (j + 1) v) (j + 2) := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd] at hx
  obtain ⟨v, hv, hdist⟩ := exists_mem_latticeCubeSet_sub_mem_cubeSet hj hx
  refine ⟨v, hv, ?_⟩
  let z := triadicLatticePoint (j + 1) v
  have hz : ‖x - z‖ ≤ (3 : ℝ) ^ (j + 1) / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hi := (mem_cubeSet_originCube_iff.1 hdist) i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hi.1, hi.2]
  intro y hy
  have h := (norm_sub_le_norm_sub_add_norm_sub y x z).trans_lt
    (add_lt_add_of_lt_of_le (mem_cube_iff_norm_sub_lt.1 hy) hz)
  refine mem_cube_iff_norm_sub_lt.2 (h.trans_le ?_)
  have h₁ : (3 : ℝ) ^ (j + 1) = 3 ^ j * 3 := zpow_add_one₀ three_pos.ne' j
  have h₂ : (3 : ℝ) ^ (j + 2) = 3 ^ (j + 1) * 3 := by
    rw [show j + 2 = j + 1 + 1 by omega, zpow_add_one₀ three_pos.ne']
  rw [h₂, h₁]
  linarith only [zpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) j]

private theorem base_clip_constants (d : ℕ) {α : ℝ} (hα : 1 / 2 ≤ α) (hα' : α ≤ 1) :
    0 ≤ clipScaleStepConstant d α ∧
      clipLocalHolderConstant d α ≤ 6 * (campanatoTailConstant (1 / 2) + 3) * ballVolumePrice 6 d ∧
      clipScaleStepConstant d α ≤ 3 * ballVolumePrice 6 d := by
  have hpow : (3 : ℝ) ^ α ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα'
  have htail : campanatoTailConstant α ≤ campanatoTailConstant (1 / 2) := by
    unfold campanatoTailConstant
    apply inv_anti₀ (one_sub_campanatoRatio_pos (by norm_num))
    exact sub_le_sub_left
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα) _
  refine ⟨clipScaleStepConstant_nonneg d α, ?_, ?_⟩
  · unfold clipLocalHolderConstant
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((mul_le_mul_of_nonneg_left hpow two_pos.le).trans_eq (by norm_num)) (add_le_add htail hpow)
        (add_nonneg (campanatoTailConstant_pos (by linarith only [hα])).le
          (Real.rpow_nonneg three_pos.le _)) (by norm_num)) (ballVolumePrice_nonneg 6 d)
  · unfold clipScaleStepConstant
    exact (mul_le_mul_of_nonneg_left hpow (ballVolumePrice_nonneg 6 d)).trans_eq (mul_comm ..)

/-- The lattice oscillation bound of (08:371) implies the uniform Hölder bound
on the inner cube of (08:373). The exponent gap is `1/h` in the application. -/
theorem exists_baseHolder_on_interior_cube (d : ℕ) [NeZero d] :
    ∃ C ≥ (1 : ℝ), ∀ (l k : ℤ), l - 2 ≤ k → k ≤ l - 1 → ∀ (f : Vec d → ℝ), MemScalarL2 (cube 0 l) f →
      ∀ {β K : ℝ}, 0 ≤ β → β ≤ 1 / 2 → 0 ≤ K →
      (∀ j ≤ l - 1, ∀ v ∈ latticeCubeSet d (j - 1) k,
        cubeOscillation (cube (triadicLatticePoint (j - 1) v) j) j f ≤
          K * (3 : ℝ) ^ (β * ((l : ℝ) - j))) →
      ∃ g : Vec d → ℝ, g =ᵐ[volume.restrict (cube (0 : Vec d) k)] f ∧
        HolderSeminormBoundOn (cube (0 : Vec d) k) (1 - β)
          (C * K * (3 : ℝ) ^ (β * l)) g := by
  let P := ballVolumePrice 6 d
  let H := 6 * (campanatoTailConstant (1 / 2) + 3) * P
  let A := (3 : ℝ) ^ ((d : ℝ) + 2)
  let C := max 1 (9 * H * (3 * P) * (2 * A))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro l k hk₀ hk₁ f hf β K hβ hβ' hK hosc
  let α := 1 - β
  have hα : 1 / 2 ≤ α := by dsimp [α]; linarith only [hβ']
  have hα' : α ≤ 1 := sub_le_self _ hβ
  have hα₀ : 0 < α := by linarith only [hα]
  let W := cube (0 : Vec d) l
  let S := cube (0 : Vec d) k
  let Rm := (3 : ℝ) ^ l / 2
  let Rtop := (3 : ℝ) ^ (l - 3) / 2
  let r := Rtop / 3
  have hW : W = ball 0 Rm := base_cube_ball ..
  let Rs := (3 : ℝ) ^ k / 2
  have hS : S = ball 0 Rs := base_cube_ball ..
  have hRs : Rs ≤ 9 * Rtop := by
    have hh := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk₁
    dsimp only [Rs, Rtop]
    rw [show l - 1 = l - 3 + 2 by omega, zpow_add₀ three_pos.ne'] at hh
    norm_num at hh
    linarith only [hh]
  have hRt : 0 < Rtop := by dsimp only [Rtop]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have htr : 3 * r = Rtop := by dsimp only [r]; ring
  have hRm : Rm = 27 * Rtop := by
    dsimp only [Rm, Rtop]
    rw [zpow_sub₀ three_pos.ne', show (3 : ℝ) ^ (3 : ℤ) = 27 by norm_num]
    ring
  have htop : Rtop ≤ Rm := by linarith only [hRm, hRt]
  have hsub : S ⊆ ball 0 Rm := hS ▸ ball_subset_ball (by linarith only [hRm, hRt, hRs])
  have hmargin (x : Vec d) (hx : x ∈ S) {ρ : ℝ} (hρ : ρ ≤ Rtop) :
      ball x ρ ⊆ ball 0 Rm := by
    rw [hS, mem_ball] at hx
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith only [dist_triangle y x 0, hx, hy, hρ, hRm, hRt, hRs]
  let F := W.indicator f
  have hWm := (cube_isDomain (0 : Vec d) l).1.measurableSet
  have hFW : F =ᵐ[volume.restrict W] f :=
    (ae_restrict_mem hWm).mono fun _ hy ↦ Set.indicator_of_mem hy _
  have hF : MemLp F 2 (volume.restrict (ball 0 Rm)) := hW ▸ hf.ae_eq hFW.symm
  let : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) l).2.1.measure_lt_top.ne
  have hInt : LocallyIntegrable F volume :=
    (IntegrableOn.integrable_indicator (hf.integrable one_le_two) hWm).locallyIntegrable
  let L := (2 : ℝ) ^ α * A * K * (3 : ℝ) ^ (β * l)
  have hA : 0 ≤ A := Real.rpow_nonneg three_pos.le _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hdec : HasClipTriadicOscillationDecayOn 0 Rm S Rtop α L F := by
    intro x hx n
    let j := l - 3 - (n : ℤ)
    have hj : j ≤ l - 3 := by dsimp only [j]; omega
    obtain ⟨v, hv, hcover⟩ := base_inner_cover (j := j) (by omega) hx
    let z := triadicLatticePoint (j + 1) v
    have hball : clipBall 0 Rm x (triadicRadius Rtop n) = cube x j := by
      rw [show clipBall 0 Rm x (triadicRadius Rtop n) = ball x (triadicRadius Rtop n)
        from Set.inter_eq_left.2 (hmargin x hx (triadicRadius_le hRt.le _)), base_cube_ball]
      exact congrArg (ball x) (triadicRadius_half_zpow (l - 3) n)
    have hQ : cube z (j + 2) ⊆ W := by
      have hz : z ∈ S := by
        change z ∈ cube (0 : Vec d) k
        rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd]
        exact hv
      have hz' : ‖z - 0‖ < Rs := mem_cube_iff_norm_sub_lt.1 hz
      have hscale : (3 : ℝ) ^ (j + 2) / 2 ≤ 9 * Rtop := by
        exact (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num)
          (show j + 2 ≤ l - 1 by omega)) two_pos.le).trans (by
          dsimp only [Rtop]
          rw [show l - 1 = l - 3 + 2 by omega, zpow_add₀ three_pos.ne']
          norm_num
          linarith only [])
      intro y hy
      refine mem_cube_iff_norm_sub_lt.2 ?_
      change ‖y - 0‖ < Rm
      have hy' := mem_cube_iff_norm_sub_lt.1 hy
      linarith only [hy', hz', hscale, hRs, hRt, hRm, norm_sub_le_norm_sub_add_norm_sub y z 0]
    have hsub' : cube x j ⊆ W := hcover.trans hQ
    have hFF := ae_restrict_of_ae_restrict_of_subset hsub' hFW
    have hm : volumeAverage (cube x j) F = volumeAverage (cube x j) f := by
      unfold volumeAverage
      rw [integral_congr_ae hFF]
    have hnorm : normalizedL2On (cube x j) (fun y ↦ F y - volumeAverage (cube x j) F) =
        normalizedL2On (cube x j) (fun y ↦ f y - volumeAverage (cube x j) f) := by
      unfold normalizedL2On volumeAverage
      refine congrArg Real.sqrt (congrArg ((volume (cube x j)).toReal⁻¹ * ·) ?_)
      exact integral_congr_ae (hFF.mono fun y hy ↦ by
        change (F y - volumeAverage (cube x j) F) ^ 2 = (f y - volumeAverage (cube x j) f) ^ 2
        rw [hm, hy])
    have hc := cubeOscillation_le_of_subset (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
      (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
      (by simpa only [compare_rotCube_one] using hcover)
      (by simpa only [compare_rotCube_one] using hf.mono_measure (Measure.restrict_mono hQ le_rfl))
    rw [compare_rotCube_one, compare_rotCube_one] at hc
    have he : (((j + 2 : ℤ) : ℝ) - j) * (d + 2) / 2 = (d : ℝ) + 2 := by
      push_cast
      ring
    rw [he] at hc
    have hb := hosc (j + 2) (by omega) v (by simpa only [show j + 2 - 1 = j + 1 by omega] using hv)
    rw [show j + 2 - 1 = j + 1 by omega] at hb
    have hp : (3 : ℝ) ^ (β * ((l : ℝ) - (j + 2 : ℤ))) ≤ 3 ^ (β * ((l : ℝ) - j)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by push_cast; linarith) hβ)
    have hosc' := hc.trans
      (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hp hK)) hA)
    have hnorm' : normalizedL2On (cube x j) (fun y ↦ f y - volumeAverage (cube x j) f) ≤
        (3 : ℝ) ^ j * (A * (K * (3 : ℝ) ^ (β * ((l : ℝ) - j)))) := by
      have hh := mul_le_mul_of_nonneg_left hosc' (zpow_nonneg three_pos.le j)
      rw [cubeOscillation, ← mul_assoc, ← zpow_add₀ three_pos.ne', add_neg_cancel, zpow_zero,
        one_mul] at hh
      exact hh
    rw [hball, hnorm]
    refine hnorm'.trans_eq ?_
    dsimp only [L, Rtop]
    rw [triadicRadius_half_zpow, show l - 3 - (n : ℤ) = j from rfl,
      Real.div_rpow (zpow_nonneg three_pos.le _) (by norm_num), ← Real.rpow_intCast,
      ← Real.rpow_mul three_pos.le]
    rw [show (3 : ℝ) ^ (j : ℝ) * (A * (K * (3 : ℝ) ^ (β * ((l : ℝ) - j)))) =
      A * K * ((3 : ℝ) ^ (j : ℝ) * (3 : ℝ) ^ (β * ((l : ℝ) - j))) by ring,
      ← Real.rpow_add three_pos]
    have hexp : (j : ℝ) + β * ((l : ℝ) - j) = β * l + (j : ℝ) * α := by dsimp [α]; ring
    rw [hexp, Real.rpow_add three_pos]
    have htwo : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp
  have hcamp := hasClipCampanatoDecayOn_of_triadic hRt htop hα₀.le hL hsub hF hdec
  let g := campanatoRepresentative F r
  have hrep := campanatoRepresentative_ae_eq_of_clip hr (by dsimp only [r]; linarith only [hRt])
    htop hα₀ hsub hF hcamp hInt
  have hae : g =ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_of_ae hrep, ae_restrict_mem (cube_isDomain (0 : Vec d) k).1.measurableSet]
      with x hx hxS
    exact (hx hxS).trans (Set.indicator_of_mem (hW.symm ▸ hsub hxS) _)
  have hhold := holderSeminormBoundOn_clip_campanatoRepresentative (N := 54) hr htr.le
    htop hα₀ (mul_nonneg (clipScaleStepConstant_nonneg d α) hL)
    hsub (hS.symm ▸ convex_ball 0 _) subset_rfl (by norm_num)
    (fun x hx y hy ↦ (norm_sub_le_two_mul_of_mem_ball (hS ▸ hx) (hS ▸ hy)).trans (by
      dsimp only [r]; linarith only [hRs])) hF hcamp
  obtain ⟨hstep₀, hholdC, hstep⟩ := base_clip_constants d hα hα'
  have hP : 0 ≤ P := ballVolumePrice_nonneg 6 d
  have hH : 0 ≤ H := by
    dsimp only [H]
    exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
      (campanatoTailConstant_pos (by norm_num)).le (by norm_num))) hP
  have htwo : (2 : ℝ) ^ α ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα'
  have hN : (54 : ℝ) ^ (1 - α) ≤ 9 := by
    calc
      _ ≤ (54 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 9 := by rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  refine ⟨g, hae, hhold.mono_const ?_⟩
  norm_num only [Nat.cast_ofNat]
  dsimp only [L]
  calc
    _ ≤ 9 * (H * ((3 * P) * (2 * A * K * (3 : ℝ) ^ (β * l)))) := by
      have h3 : 0 ≤ (3 : ℝ) ^ (β * l) := Real.rpow_nonneg three_pos.le _
      have hL' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo hA) hK) h3
      have hstep' := mul_le_mul hstep hL' (by positivity) (mul_nonneg (by norm_num) hP)
      have hlocal := mul_le_mul hholdC hstep'
        (mul_nonneg hstep₀ (by positivity)) hH
      exact mul_le_mul hN hlocal
        (mul_nonneg (clipLocalHolderConstant_nonneg d hα₀) (mul_nonneg hstep₀ (by positivity)))
        (by norm_num)
    _ = (9 * H * (3 * P) * (2 * A)) * K * (3 : ℝ) ^ (β * l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hK)
      (Real.rpow_nonneg three_pos.le _)

end AnomalousScaling.Weighted
