module

public import Mathlib.Probability.Martingale.Basic

/-! # `euclidNorm`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The Euclidean norm `|v| := (v · v)^{1/2}` of a vector of `ℝ^d` (`01-statements.tex:10`). -/
noncomputable def euclidNorm (v : Fin d → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

end MatrixChaos
