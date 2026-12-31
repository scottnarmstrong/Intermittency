module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Minkowski and Hölder for weighted sums (Proposition 4.3, Step 3)

A nonnegative function bounded by a finite sum `∑ wᵢ Wᵢ Gᵢ` has its `L^r` norm bounded by
`∑ wᵢ ‖Wᵢ‖_{L^p} ‖Gᵢ‖_{L^q}` when `1/r = 1/p + 1/q`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

/-- The `L^p` norm of a nonnegative function as a power of a lower integral. -/
theorem liosc_eLpNorm_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) {p : ℝ} (hp : 0 < p)
    {f : X → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) (by simp) hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [Real.enorm_eq_ofReal (hf x), ENNReal.ofReal_rpow_of_nonneg (hf x) hp.le]

/-- Minkowski's and Hölder's inequalities for a weighted sum of products. -/
theorem liosc_lnorm_le_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) {r p q : ℝ}
    (hr : 1 ≤ r) (hp : 0 < p) (hq : 0 < q) (hpq : 1 / r = 1 / p + 1 / q)
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} {W G : ι → X → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∀ i ∈ s, Measurable (W i)) (hG : ∀ i ∈ s, Measurable (G i))
    (hW₀ : ∀ i ∈ s, ∀ x, 0 ≤ W i x) (hG₀ : ∀ i ∈ s, ∀ x, 0 ≤ G i x)
    {A B : ι → ℝ≥0∞}
    (hA : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (W i x ^ p) ∂μ) ^ (1 / p) ≤ A i)
    (hB : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (G i x ^ q) ∂μ) ^ (1 / q) ≤ B i) :
    (∫⁻ x, ENNReal.ofReal ((∑ i ∈ s, w i * (W i x * G i x)) ^ r) ∂μ) ^ (1 / r) ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * (A i * B i) := by
  have hr0 : 0 < r := by linarith
  have hS₀ (x : X) : 0 ≤ ∑ i ∈ s, w i * (W i x * G i x) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (mul_nonneg (hW₀ i hi x) (hG₀ i hi x))
  have hHolder : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
      ← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le)
        (inv_nonneg.mpr hq.le)]
    simpa only [one_div] using congrArg ENNReal.ofReal hpq.symm
  rw [← liosc_eLpNorm_eq μ hr0 (f := fun x ↦ ∑ i ∈ s, w i * (W i x * G i x)) (Finset.measurable_sum _ fun i hi ↦
    ((hW i hi).mul (hG i hi)).const_mul _) hS₀]
  calc
    eLpNorm (fun x ↦ ∑ i ∈ s, w i * (W i x * G i x)) (ENNReal.ofReal r) μ =
        eLpNorm (∑ i ∈ s, fun x ↦ w i * (W i x * G i x)) (ENNReal.ofReal r) μ := by
      congr 1
      ext x
      simp only [Finset.sum_apply]
    _ ≤ ∑ i ∈ s, eLpNorm (fun x ↦ w i * (W i x * G i x)) (ENNReal.ofReal r) μ :=
      eLpNorm_sum_le (by simpa using hr)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hWG : eLpNorm (fun x ↦ W i x * G i x) (ENNReal.ofReal r) μ ≤
          eLpNorm (W i) (ENNReal.ofReal p) μ * eLpNorm (G i) (ENNReal.ofReal q) μ :=
        eLpNorm_smul_le_mul_eLpNorm (hW i hi).aestronglyMeasurable (hG i hi).aestronglyMeasurable
      have hc : eLpNorm (fun x ↦ w i * (W i x * G i x)) (ENNReal.ofReal r) μ =
          ENNReal.ofReal (w i) * eLpNorm (fun x ↦ W i x * G i x) (ENNReal.ofReal r) μ := by
        have := eLpNorm_const_smul (w i) (fun x ↦ W i x * G i x) (ENNReal.ofReal r) μ
        rw [Real.enorm_eq_ofReal (hw i hi)] at this
        exact this
      rw [hc]
      refine mul_le_mul' le_rfl (hWG.trans (mul_le_mul' ?_ ?_))
      · rw [liosc_eLpNorm_eq μ hp (hW i hi) (hW₀ i hi)]
        exact hA i hi
      · rw [liosc_eLpNorm_eq μ hq (hG i hi) (hG₀ i hi)]
        exact hB i hi

end LagrangianIntermittency
