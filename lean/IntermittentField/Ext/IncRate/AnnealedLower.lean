module

public import IntermittentField.Exponents.Projections.Face
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import IntermittentField.Ext.IncLower.Increment
import IntermittentField.Corollaries.Wedge.CellAvg
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Annealed form of the increment lower estimate

Apply Minkowski over the shell law to Lemma 11.7. This is the step in
*The intermittent field*, 08-exponents.tex:425–426 which precedes the block-mixing input.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- Lemma 11.7 in the probability (L^p) norm, for a jointly measurable random
field with a.s. continuous paths on the closed unit cube. -/
theorem incrate_annealed_faceGrad_le_increment (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (u : Ω → Vec d → ℝ), Measurable (fun z : Ω × Vec d ↦ u z.1 z.2) →
      (∀ᵐ ω ∂μ, ContinuousOn (u ω) (closure (cube 0 0))) →
    ∀ n k : ℤ, 3 ≤ k → n + k ≤ -2 →
    ∀ r : ℝ, (3 : ℝ) ^ n ≤ r → r < (3 : ℝ) ^ (n + 1) →
    ∀ v : Vec d, vecNorm v = 1 → ∀ p : ℝ, 2 ≤ p →
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n + k) (-2)) fun y ↦
        |vecDot v (cubeFaceGrad (latticePt (n + k) y) (n + k) (u ω))| ^ p) ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, ENNReal.ofReal (volumeAverage (cube 0 (-2)) fun x ↦
        |(u ω (x + r • v) - u ω x) / r| ^ p) ∂μ) ^ (1 / p) +
      ENNReal.ofReal (C * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p))) *
        ∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ))) *
          (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n + 1 - s) (-2)) fun y ↦
            vecNorm (cubeFaceGrad (latticePt (n + 1 - s) y) (n + 1 - s) (u ω)) ^ p) ∂μ) ^ (1 / p) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := faceGrad_le_increment_lib d hd
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ u hu huC n k hk hnk r hr hrr v hv p hp
  let q := 1 / p
  let a := ENNReal.ofReal (C * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p)))
  let w (s : ℕ) := (3 : ℝ) ^ (-(s : ℤ))
  let A (ω : Ω) := cellAvg (cellIndex d (n + k) (-2)) fun y ↦
    |vecDot v (cubeFaceGrad (latticePt (n + k) y) (n + k) (u ω))| ^ p
  let X (ω : Ω) := volumeAverage (cube 0 (-2)) fun x ↦ |(u ω (x + r • v) - u ω x) / r| ^ p
  let B (s : ℕ) (ω : Ω) := cellAvg (cellIndex d (n + 1 - s) (-2)) fun y ↦
    vecNorm (cubeFaceGrad (latticePt (n + 1 - s) y) (n + 1 - s) (u ω)) ^ p
  let Ap (ω : Ω) := ENNReal.ofReal (A ω) ^ q
  let Xp (ω : Ω) := ENNReal.ofReal (X ω) ^ q
  let Bp (s : ℕ) (ω : Ω) := ENNReal.ofReal (w s) * ENNReal.ofReal (B s ω) ^ q
  have hp₀ : 0 < p := by linarith
  have hq : 0 ≤ q := one_div_nonneg.mpr hp₀.le
  have hw (s : ℕ) : 0 ≤ w s := zpow_nonneg (by norm_num) _
  have havg (S : Set (Vec d)) {f : Ω × Vec d → ℝ} (hf : Measurable f) :
      Measurable (fun ω ↦ volumeAverage S (fun x ↦ f (ω, x))) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).measurable.const_mul _
  have hface (c : Vec d) (l : ℤ) : Measurable (fun ω ↦ cubeFaceGrad c l (u ω)) := by
    have H (i : Fin d) (t : ℝ) : Measurable (fun ω ↦ cubeFaceAvg c l i t (u ω)) := by
      have ht : Measurable (fun x : Vec d ↦ Function.update x i t) := measurable_update_left
      exact havg (cube c l) (f := fun z ↦ u z.1 (Function.update z.2 i t))
        (hu.comp (measurable_fst.prodMk (ht.comp measurable_snd)))
    exact measurable_pi_iff.2 fun i ↦
      ((H i _).sub (H i _)).const_mul _
  have hcell {l : ℤ} {f : cellIndex d l (-2) → Ω → ℝ} (hf : ∀ y, Measurable (f y)) :
      Measurable (fun ω ↦ cellAvg (cellIndex d l (-2)) (fun y ↦ f y ω)) := by
    let : Fintype (cellIndex d l (-2)) := (finite_cellIndex d l (-2)).fintype
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact (Finset.measurable_fun_sum _ fun y _ ↦ hf y).div_const _
  have hA : Measurable A := hcell fun y ↦
    ((continuous_abs.comp (by
      show Continuous (vecDot v)
      unfold vecDot
      fun_prop)).measurable.comp (hface (latticePt (n + k) y) (n + k))).pow_const _
  have hX : Measurable X := havg _ <| (continuous_abs.measurable.comp <|
    ((hu.comp (measurable_fst.prodMk (measurable_snd.add_const (r • v)))).sub hu).div_const r).pow_const _
  have hB (s : ℕ) : Measurable (B s) := hcell fun y ↦
    (Fresh.Vector.continuous_euclideanVecNorm.measurable.comp (hface _ _)).pow_const _
  have hAp : Measurable Ap := hA.ennreal_ofReal.pow_const _
  have hXp : Measurable Xp := hX.ennreal_ofReal.pow_const _
  have hBp (s : ℕ) : Measurable (Bp s) := ((hB s).ennreal_ofReal.pow_const _).const_mul _
  have hA₀ (ω : Ω) : 0 ≤ A ω :=
    Corollaries.Wedge.wedge_cellAvg_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hX₀ (ω : Ω) : 0 ≤ X ω :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hB₀ (s : ℕ) (ω : Ω) : 0 ≤ B s ω :=
    Corollaries.Wedge.wedge_cellAvg_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  have hpt : ∀ᵐ ω ∂μ, Ap ω ≤ Xp ω + a * ∑' s, Bp s ω := by
    filter_upwards [huC] with ω hω
    have H := HC (u ω) hω n k hk hnk r hr hrr v hv p hp
    change ENNReal.ofReal (A ω ^ q) ≤ ENNReal.ofReal (X ω ^ q) + a *
      ∑' s, ENNReal.ofReal (w s * B s ω ^ q) at H
    simpa only [ENNReal.ofReal_mul (hw _), ENNReal.ofReal_rpow_of_nonneg (hA₀ ω) hq,
      ENNReal.ofReal_rpow_of_nonneg (hX₀ ω) hq, ENNReal.ofReal_rpow_of_nonneg (hB₀ _ ω) hq,
      Ap, Xp, Bp] using H
  let P := ENNReal.ofReal p
  have hP : 1 ≤ P := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hn (f : Ω → ℝ≥0∞) (hf : Measurable f) :
      eLpNorm f P μ = (∫⁻ ω, f ω ^ p ∂μ) ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp₀).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le]
    rfl
  have hqp : q * p = 1 := one_div_mul_cancel hp₀.ne'
  have hnAp : eLpNorm Ap P μ = (∫⁻ ω, ENNReal.ofReal (A ω) ∂μ) ^ q := by
    rw [hn _ hAp]
    simp only [Ap, ← ENNReal.rpow_mul, hqp, ENNReal.rpow_one]
  have hnXp : eLpNorm Xp P μ = (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) ^ q := by
    rw [hn _ hXp]
    simp only [Xp, ← ENNReal.rpow_mul, hqp, ENNReal.rpow_one]
  have hnBp (s : ℕ) : eLpNorm (Bp s) P μ =
      ENNReal.ofReal (w s) * (∫⁻ ω, ENNReal.ofReal (B s ω) ∂μ) ^ q := by
    rw [hn _ (hBp s)]
    simp only [Bp, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, hqp, ENNReal.rpow_one]
    rw [lintegral_const_mul'' _ (hB s).ennreal_ofReal.aemeasurable, ENNReal.mul_rpow_of_nonneg _ _ hq,
      ← ENNReal.rpow_mul, mul_comm p q, hqp, ENNReal.rpow_one]
  have hSum : Measurable (fun ω : Ω ↦ ∑' s : ℕ, Bp s ω) := Measurable.tsum hBp
  have hWeighted := hSum.const_mul a
  change _ ≤ (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) ^ q + a *
    ∑' s, ENNReal.ofReal (w s) * (∫⁻ ω, ENNReal.ofReal (B s ω) ∂μ) ^ q
  rw [← hnAp, ← hnXp]
  simp_rw [← hnBp]
  calc
    _ ≤ eLpNorm (fun ω ↦ Xp ω + a * ∑' s, Bp s ω) P μ :=
      eLpNorm_mono_enorm_ae hAp.aestronglyMeasurable (hpt.mono fun _ h ↦ by simpa only [enorm_eq_self] using h)
    _ ≤ eLpNorm Xp P μ + eLpNorm (fun ω ↦ a * ∑' s, Bp s ω) P μ :=
      eLpNorm_add_le hP
    _ ≤ _ := by
      refine add_le_add le_rfl ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := a)
        (g := fun ω ↦ ∑' s : ℕ, Bp s ω) P hWeighted.aestronglyMeasurable
        (.of_forall fun ω ↦ by simp only [enorm_eq_self]; rfl)).trans ?_)
      exact mul_le_mul_right (TwoLevel.windowAB_eLpNorm_tsum_le hBp hP ENNReal.ofReal_ne_top) _

end IntermittentField
