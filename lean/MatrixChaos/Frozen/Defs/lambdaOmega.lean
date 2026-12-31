module

public import Mathlib.Probability.Independence.Basic

/-! # `lambdaOmega`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:22`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `λ_Ω := 2 σ_Ω² / (d - 1)` (e.tensor). -/
noncomputable def lambdaOmega (d : ℕ) (σΩ2 : ℝ) : ℝ := 2 * σΩ2 / (d - 1)

end MatrixChaos
