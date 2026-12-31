module

public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.tensorB

/-! # `tensorA`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:24`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `a(𝖢) := c(𝖢)/2 - b(𝖢)`. -/
noncomputable def tensorA (d : ℕ) (σS2 σΩ2 : ℝ) : ℝ := tensorC σS2 σΩ2 / 2 - tensorB d σS2

end MatrixChaos
