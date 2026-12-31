module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # `SatisfiesK2`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- Condition (K2) (`01-statements.tex:327`), with its data `κ₀` and `φ` explicit: `k₀ = κ₀ φ * φ̃`, where
`κ₀ > 0`, `φ̃(z) := φ(-z)` and `φ ∈ C_c^∞(ℝ^d)` is nonnegative, supported in `B(0, 1/2)`, with `‖φ‖_{L²} = 1`.
The convolution is written out: `(φ * φ̃)(z) = ∫ φ(y) φ(y - z) dy`. -/
def SatisfiesK2 (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (κ₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < κ₀ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧
    tsupport φ ⊆ Metric.ball 0 (1 / 2) ∧ ∫ z, φ z ^ 2 = 1 ∧
    ∀ z, k₀ z = κ₀ * ∫ y, φ y * φ (y - z)

end MatrixChaos
