module

public import Mathlib.Probability.Martingale.Basic

/-! # `muOmega`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:359-362`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The numbers (e.sep.mu): `μ_Ω := (σ_Ω² - σ_S²) / (d - 1)`. -/
noncomputable def muOmega (d : ℕ) (σS2 σΩ2 : ℝ) : ℝ := (σΩ2 - σS2) / ((d : ℝ) - 1)

end MatrixChaos
