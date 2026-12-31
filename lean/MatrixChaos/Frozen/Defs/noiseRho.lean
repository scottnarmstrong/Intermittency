module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # `noiseRho`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:410-413`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- `ρ_t` of (e.noise.const): `e^{(γ - d) t / 2}` if `γ > d`, `t^{1/2}` if `γ = d` (used only for
`γ ≥ d`). -/
noncomputable def noiseRho (d : ℕ) (γ : ℝ) (t : ℝ≥0) : ℝ :=
  if γ = d then Real.sqrt t else Real.exp ((γ - d) * t / 2)

end MatrixChaos
