module

public import Mathlib.Probability.Independence.Basic

/-! # `tensorB`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:24`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `b(𝖢) := 2 σ_S² / (d + 2)`. -/
noncomputable def tensorB (d : ℕ) (σS2 : ℝ) : ℝ := 2 * σS2 / (d + 2)

end MatrixChaos
