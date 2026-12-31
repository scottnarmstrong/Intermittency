module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Martingale.Basic

/-! # `angularGenerator`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:180-183`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The operator (e.angular.gen):
`𝓛 g(y) := ((d + 1) |y|² Δg(y) - 2 D²g(y)[y, y]) / (2 (d - 1)(d + 2))`. -/
noncomputable def angularGenerator (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  (((d : ℝ) + 1) * (y ⬝ᵥ y) *
      ∑ i, fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single i 1) -
    2 * fderiv ℝ (fderiv ℝ g) y y y) / (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2))

end MatrixChaos
