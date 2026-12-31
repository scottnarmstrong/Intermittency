module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Martingale.Basic

/-! # `stochSum`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:78-80`.

A literal finite sum: the stochastic integral is the limit of these sums. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Stochastic Riemann sum on `[a, b]` over `N` equal steps `s_j = a + j (b - a) / N`:
`∑_{j<N} Zl_θ(j) (B(s_{j+1}) - B(s_j)) Zr_θ(j)` with `Z_θ(j) = (1 - θ) Z(s_j) + θ Z(s_{j+1})`.
`θ = 0`: Itô; `θ = 1/2`: Stratonovich; `θ = 1`: backward Itô. -/
noncomputable def stochSum (θ : ℝ) (B Zl Zr : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ≥0) (N : ℕ)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ Finset.range N,
    ((1 - θ) • Zl (a + j * (b - a) / N) ω + θ • Zl (a + (j + 1) * (b - a) / N) ω) *
      (B (a + (j + 1) * (b - a) / N) ω - B (a + j * (b - a) / N) ω) *
      ((1 - θ) • Zr (a + j * (b - a) / N) ω + θ • Zr (a + (j + 1) * (b - a) / N) ω)

end MatrixChaos
