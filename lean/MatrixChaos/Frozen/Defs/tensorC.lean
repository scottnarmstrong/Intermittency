module

public import Mathlib.Probability.Independence.Basic

/-! # `tensorC`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:24`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `c(𝖢) := σ_S² + σ_Ω²`. -/
def tensorC (σS2 σΩ2 : ℝ) : ℝ := σS2 + σΩ2

end MatrixChaos
