module

public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.Defs.tensorA

/-! # `tensorAExp`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:24`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `A_𝖢(p) := a(𝖢) p + b(𝖢) p² / 2`. -/
noncomputable def tensorAExp (d : ℕ) (σS2 σΩ2 p : ℝ) : ℝ :=
  tensorA d σS2 σΩ2 * p + tensorB d σS2 / 2 * p ^ 2

end MatrixChaos
