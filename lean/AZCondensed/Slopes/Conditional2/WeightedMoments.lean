module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import AZCondensed.TwoLevel.Comparison.Moments
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Probability.Independence.Integration

/-! # Weighted matrix moments and independence of the weight -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]

/-- Minkowski's inequality for matrix sums under a nonnegative weight. -/
theorem weightedMatrix_sum_moment_le {μ : Measure Ω} {W : Ω → ℝ≥0∞}
    (hW : AEMeasurable W μ) (hWfin : ∀ᵐ ω ∂μ, W ω < ⊤)
    {q : ℝ} (hq : 1 ≤ q) (s : Finset ι) (F : ι → Ω → Mat d)
    (hF : ∀ r ∈ s, AEMeasurable (F r) μ) :
    (∫⁻ ω, W ω * (ENNReal.ofReal (matrixOperatorNorm (∑ r ∈ s, F r ω))) ^ q ∂μ) ^ (1 / q) ≤
      ∑ r ∈ s, (∫⁻ ω, W ω * (ENNReal.ofReal (matrixOperatorNorm (F r ω))) ^ q ∂μ) ^ (1 / q) := by
  apply TwoLevel.weightedMoment_le_finset_sum hW hWfin hq s
    (fun r ω ↦ ENNReal.ofReal (matrixOperatorNorm (F r ω)))
    (fun r hr ↦ (ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable
      (hF r hr)).ennreal_ofReal)
  intro ω
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ matrixOperatorNorm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, matrixOperatorNorm_zero, le_rfl]
  | insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    exact (by
      simpa only [add_sub_cancel_left] using
        matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
          (F r ω + ∑ j ∈ s, F j ω) (F r ω) :
      matrixOperatorNorm (F r ω + ∑ j ∈ s, F j ω) ≤
        matrixOperatorNorm (F r ω) + matrixOperatorNorm (∑ j ∈ s, F j ω)).trans (add_le_add le_rfl (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

/-- Independence factors the matrix moment under a weight of mean two. -/
theorem weightedMatrix_moment_le_two_mul_eLpNorm {μ : Measure Ω} {W : Ω → ℝ≥0∞}
    {X : Ω → Mat d} (hW : AEMeasurable W μ) (hW₂ : ∫⁻ ω, W ω ∂μ = 2)
    (hX : AEMeasurable X μ) (hi : IndepFun W X μ) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω, W ω * (ENNReal.ofReal (matrixOperatorNorm (X ω))) ^ q ∂μ) ^ (1 / q) ≤
      2 * eLpNorm (fun ω ↦ matrixOperatorNorm (X ω)) (ENNReal.ofReal q) μ := by
  let f (A : Mat d) := (ENNReal.ofReal (matrixOperatorNorm A)) ^ q
  have hf : Measurable f := ShellField.continuous_matrixOperatorNorm.measurable.ennreal_ofReal.pow_const q
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' hW (hf.comp_aemeasurable hX)
    (hi.comp measurable_id hf)
  have he : (∫⁻ ω, (f ∘ X) ω ∂μ) ^ (1 / q) =
      eLpNorm (fun ω ↦ matrixOperatorNorm (X ω)) (ENNReal.ofReal q) μ := by
    have hq₀ : 0 < q := by linarith
    have hXm : AEMeasurable (fun ω ↦ matrixOperatorNorm (X ω)) μ :=
      ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable hX
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq₀).ne'
      ENNReal.ofReal_ne_top hXm.aestronglyMeasurable, ENNReal.toReal_ofReal hq₀.le]
    congr 1
    apply lintegral_congr
    intro ω
    rw [Real.enorm_eq_ofReal (matrixOperatorNorm_nonneg _)]
    rfl
  change (∫⁻ ω, (W * (f ∘ X)) ω ∂μ) ^ (1 / q) ≤ _
  rw [h, hW₂, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), he]
  exact mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    ((div_le_iff₀ (by linarith : 0 < q)).2 (by simpa only [one_mul] using hq))).trans_eq
      (ENNReal.rpow_one _)) le_rfl

end AZCondensed.Slopes
