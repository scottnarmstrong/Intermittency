module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # `noiseH`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:409`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- `H(w) := ∫_0^1 (1 - k₀(u w)) u⁻¹ du` (`01-statements.tex:410`). -/
noncomputable def noiseH (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - k₀ (u • w)) / u

end MatrixChaos
