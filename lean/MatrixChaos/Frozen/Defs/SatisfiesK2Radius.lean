module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `SatisfiesK2Radius`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:483`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Condition (K2) with the support radius `R` in place of `1/2` (Theorem 5.1(iii),
`01-statements.tex:483`): `k₀ = κ₀ φ * φ̃` with `κ₀ > 0` and `φ ∈ C_c^∞(ℝ^d)` nonnegative, supported
in `B(0, R)`, with `‖φ‖_{L²} = 1`. -/
def SatisfiesK2Radius (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (κ₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ) : Prop :=
  0 < κ₀ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧
    tsupport φ ⊆ Metric.ball 0 R ∧ ∫ z, φ z ^ 2 = 1 ∧ ∀ z, k₀ z = κ₀ * ∫ y, φ y * φ (y - z)

end MatrixChaos
