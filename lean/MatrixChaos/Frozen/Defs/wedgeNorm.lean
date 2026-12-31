module

public import Mathlib.Probability.Martingale.Basic

/-! # `wedgeNorm`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:112-117`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The norm `|v_1 ∧ ⋯ ∧ v_k|` of a wedge product of vectors of `ℝ^d`: the square root of the
Gram determinant `det (v_a · v_b)_{a,b}`. -/
noncomputable def wedgeNorm {k : ℕ} (v : Fin k → Fin d → ℝ) : ℝ :=
  Real.sqrt (Matrix.of fun a b => v a ⬝ᵥ v b).det

end MatrixChaos
