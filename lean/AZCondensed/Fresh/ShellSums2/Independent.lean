module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Fresh.ShellSums.Independent

/-! # Independent sums

The scalar moment and logarithmic estimates and the matrix moment estimate
for finite families of independent symmetric random variables.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02

namespace AZCondensed.Fresh.ShellSums

universe u v

/-- Lemma 4.1. For finite independent symmetric sums, the scalar moment and log-expectation
estimates share a numerical constant. The moment estimate also holds for square matrices in operator
norm with a constant depending only on dimension. -/
theorem exists_independent_scalar_and_matrix_sum_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
        {μ : Measure Ω} [IsProbabilityMeasure μ]
        (X : ι → Ω → ℝ) (b : ι → ℝ),
        iIndepFun X μ →
        (∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ) →
        (∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ |X i ω| ^ q) μ ∧
          (∫ ω, |X i ω| ^ q ∂μ) ^ (1 / q) ≤ b i * Real.sqrt q) →
        (∀ (q : ℝ), 1 ≤ q →
          Integrable (fun ω ↦ |∑ i, X i ω| ^ q) μ ∧
          (∫ ω, |∑ i, X i ω| ^ q ∂μ) ^ (1 / q) ≤
            C * Real.sqrt q * Real.sqrt (∑ i, b i ^ 2)) ∧
        Integrable (fun ω ↦ Real.exp (∑ i, X i ω)) μ ∧
          |Real.log (∫ ω, Real.exp (∑ i, X i ω) ∂μ) -
            (∑ i, ∫ ω, X i ω ^ 2 ∂μ) / 2| ≤ C * ∑ i, b i ^ 4) ∧
      ∀ d : ℕ, ∃ K : ℝ, 0 < K ∧
        ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
          {μ : Measure Ω} [IsProbabilityMeasure μ]
          (X : ι → Ω → Mat d) (b : ι → ℝ),
          iIndepFun X μ →
          (∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ) →
          (∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ matrixOperatorNorm (X i ω) ^ q) μ ∧
            (∫ ω, matrixOperatorNorm (X i ω) ^ q ∂μ) ^ (1 / q) ≤ b i * Real.sqrt q) →
          ∀ (q : ℝ), 1 ≤ q →
          Integrable (fun ω ↦ matrixOperatorNorm (∑ i, X i ω) ^ q) μ ∧
          (∫ ω, matrixOperatorNorm (∑ i, X i ω) ^ q ∂μ) ^ (1 / q) ≤
            K * Real.sqrt q * Real.sqrt (∑ i, b i ^ 2) := by
  obtain ⟨C, hC, hscalar⟩ := exists_independent_sum_bounds.{u, v}
  exact ⟨C, hC, hscalar, exists_integral_matrixOperatorNorm_sum_rpow_le.{u, v}⟩

end AZCondensed.Fresh.ShellSums
