module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Martingale.Basic

/-! # `fieldStochSumMul`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:242-245`.

A literal finite sum: the stochastic integral is the limit of these sums. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The same with a matrix field and a left matrix integrand `Z`:
`∑_{j<N} c(s_j) Z_θ(j) [(1 - θ) ΔW_j(X_{s_j}) + θ ΔW_j(X_{s_{j+1}})]`. -/
noncomputable def fieldStochSumMul {E : Type*} (θ : ℝ) (c : ℝ≥0 → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (W : ℝ≥0 → Ω → E → Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → E) (a b : ℝ≥0) (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ Finset.range N, c (a + j * (b - a) / N) •
    (((1 - θ) • Z (a + j * (b - a) / N) ω + θ • Z (a + (j + 1) * (b - a) / N) ω) *
      ((1 - θ) • (W (a + (j + 1) * (b - a) / N) ω (X (a + j * (b - a) / N) ω) -
          W (a + j * (b - a) / N) ω (X (a + j * (b - a) / N) ω)) +
        θ • (W (a + (j + 1) * (b - a) / N) ω (X (a + (j + 1) * (b - a) / N) ω) -
          W (a + j * (b - a) / N) ω (X (a + (j + 1) * (b - a) / N) ω))))

end MatrixChaos
