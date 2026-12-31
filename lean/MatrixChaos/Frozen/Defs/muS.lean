module

public import Mathlib.Probability.Martingale.Basic

/-! # `muS`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:359-362`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The numbers (e.sep.mu): `μ_S := (d - 2) σ_S² / ((d - 1)(d + 2)) - σ_Ω² / (d - 1)`. -/
noncomputable def muS (d : ℕ) (σS2 σΩ2 : ℝ) : ℝ :=
  ((d : ℝ) - 2) * σS2 / (((d : ℝ) - 1) * ((d : ℝ) + 2)) - σΩ2 / ((d : ℝ) - 1)

end MatrixChaos
