module

public import Mathlib.Probability.Martingale.Basic

/-! # `angularEigenvalue`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:185-188`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `A_d(p, j) := p (p + d) / (2 (d + 2)) - (d + 1) j (j + d - 2) / (2 (d - 1)(d + 2))`
(e.angular.eig). -/
noncomputable def angularEigenvalue (d : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  p * (p + d) / (2 * ((d : ℝ) + 2)) -
    ((d : ℝ) + 1) * j * ((j : ℝ) + d - 2) / (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2))

end MatrixChaos
