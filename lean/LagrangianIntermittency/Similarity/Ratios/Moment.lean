module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# From `L^{2r}` bounds on `ℰ` to `L^r` bounds on `K (1 + ℰ)²`

`‖(1 + ℰ)²‖_{L^r} = ‖1 + ℰ‖_{L^{2r}}² ≤ (1 + ‖ℰ‖_{L^{2r}})²` on a probability space
(the last line of the proof of Proposition 3.10, `04:59`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

theorem liratio_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E f : Ω → ℝ} (hE : AEStronglyMeasurable E μ) (hE0 : ∀ ω, 0 ≤ E ω) {K r B : ℝ}
    (hK : 0 ≤ K) (hB0 : 0 ≤ B) (hr : 1 ≤ r) (hB : eLpNorm E (ENNReal.ofReal (2 * r)) μ ≤ ENNReal.ofReal B)
    (hf : AEStronglyMeasurable f μ) (hfK : ∀ ω, ‖f ω‖ ≤ K * (1 + E ω) ^ 2) :
    eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (K * (1 + B) ^ 2) := by
  have h2r : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp : ENNReal.ofReal r * ENNReal.ofReal 2 = ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_mul (by linarith), mul_comm]
  have hmeas : AEStronglyMeasurable (fun ω ↦ 1 + E ω) μ := aestronglyMeasurable_const.add hE
  have hsq : eLpNorm (fun ω ↦ ‖1 + E ω‖ ^ (2 : ℝ)) (ENNReal.ofReal r) μ =
      eLpNorm (fun ω ↦ 1 + E ω) (ENNReal.ofReal (2 * r)) μ ^ (2 : ℝ) := by
    rw [eLpNorm_norm_rpow _ hmeas two_pos, hp]
  have h1 : eLpNorm (fun ω ↦ 1 + E ω) (ENNReal.ofReal (2 * r)) μ ≤ ENNReal.ofReal (1 + B) := by
    have hadd := eLpNorm_add_le (μ := μ) (p := ENNReal.ofReal (2 * r))
      (f := fun _ : Ω ↦ (1 : ℝ)) (g := E) h2r
    have hc : eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal (2 * r)) μ = 1 := by
      rw [eLpNorm_const _ (by simpa using by linarith) (IsProbabilityMeasure.ne_zero μ)]
      simp
    have h := hadd.trans (add_le_add le_rfl hB)
    rw [hc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hB0] at h
    exact h
  have h2 : eLpNorm (fun ω ↦ (1 + E ω) ^ 2) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal ((1 + B) ^ 2) := by
    have : (fun ω ↦ (1 + E ω) ^ 2) = fun ω ↦ ‖1 + E ω‖ ^ (2 : ℝ) := by
      funext ω
      rw [Real.norm_of_nonneg (by linarith [hE0 ω]), Real.rpow_two]
    rw [this, hsq, ENNReal.ofReal_pow (by linarith)]
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow h1 two_pos.le
  calc eLpNorm f (ENNReal.ofReal r) μ
      ≤ eLpNorm (fun ω ↦ K * (1 + E ω) ^ 2) (ENNReal.ofReal r) μ := by
        refine eLpNorm_mono hf fun ω ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg hK (sq_nonneg _))]
        exact hfK ω
    _ = ENNReal.ofReal K * eLpNorm (fun ω ↦ (1 + E ω) ^ 2) (ENNReal.ofReal r) μ := by
        have := eLpNorm_const_smul (μ := μ) K (fun ω ↦ (1 + E ω) ^ 2) (ENNReal.ofReal r)
        simpa [Pi.smul_def, Real.enorm_eq_ofReal hK] using this
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal ((1 + B) ^ 2) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hK]

end LagrangianIntermittency
