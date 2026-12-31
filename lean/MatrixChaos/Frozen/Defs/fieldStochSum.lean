module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Martingale.Basic

/-! # `fieldStochSum`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:221-225`.

A literal finite sum: the stochastic integral is the limit of these sums. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Kunita's stochastic Riemann sum of a random field `W` along a moving point `X`, with a deterministic
coefficient `c` at the left points:
`∑_{j<N} c(s_j) [(1 - θ) (W_{s_{j+1}} - W_{s_j})(X_{s_j}) + θ (W_{s_{j+1}} - W_{s_j})(X_{s_{j+1}})]`. -/
noncomputable def fieldStochSum {E V : Type*} [AddCommGroup V] [Module ℝ V] (θ : ℝ) (c : ℝ≥0 → ℝ)
    (W : ℝ≥0 → Ω → E → V) (X : ℝ≥0 → Ω → E) (a b : ℝ≥0) (N : ℕ) (ω : Ω) : V :=
  ∑ j ∈ Finset.range N, c (a + j * (b - a) / N) •
    ((1 - θ) • (W (a + (j + 1) * (b - a) / N) ω (X (a + j * (b - a) / N) ω) -
        W (a + j * (b - a) / N) ω (X (a + j * (b - a) / N) ω)) +
      θ • (W (a + (j + 1) * (b - a) / N) ω (X (a + (j + 1) * (b - a) / N) ω) -
        W (a + j * (b - a) / N) ω (X (a + (j + 1) * (b - a) / N) ω)))

end MatrixChaos
