module

public import MatrixChaos.Frozen.Defs.IsPosDefKernel

/-! # `SatisfiesK1`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- Condition (K1) (`01-statements.tex:327`): `k₀` is continuous, bounded and positive definite,
`κ₀ := k₀(0) > 0`, and there are `η, α, C₀, C₁ ∈ (0, ∞)` with `|κ₀ - k₀(z)| ≤ C₀ |z|^η` for `|z| ≤ 1` and
`|k₀(z)| ≤ C₁ (1 + |z|)^{-α}` for all `z`. -/
def SatisfiesK1 (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous k₀ ∧ (∃ C, ∀ z, |k₀ z| ≤ C) ∧ IsPosDefKernel k₀ ∧ 0 < k₀ 0 ∧
    ∃ η α C₀ C₁ : ℝ, 0 < η ∧ 0 < α ∧ 0 < C₀ ∧ 0 < C₁ ∧
      (∀ z, ‖z‖ ≤ 1 → |k₀ 0 - k₀ z| ≤ C₀ * ‖z‖ ^ η) ∧
      ∀ z, |k₀ z| ≤ C₁ * (1 + ‖z‖) ^ (-α)

end MatrixChaos
