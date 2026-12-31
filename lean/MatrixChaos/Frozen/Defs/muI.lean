module

public import Mathlib.Probability.Martingale.Basic

/-! # `muI`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:359-362`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The numbers (e.sep.mu): `μ_I := σ_S² + σ_Ω²`. -/
def muI (σS2 σΩ2 : ℝ) : ℝ := σS2 + σΩ2

end MatrixChaos
