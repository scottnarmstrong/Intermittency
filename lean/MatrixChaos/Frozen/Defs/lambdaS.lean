module

public import Mathlib.Probability.Independence.Basic

/-! # `lambdaS`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:22`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `λ_S := 2 d σ_S² / ((d - 1)(d + 2))` (e.tensor). -/
noncomputable def lambdaS (d : ℕ) (σS2 : ℝ) : ℝ := 2 * d * σS2 / ((d - 1) * (d + 2))

end MatrixChaos
