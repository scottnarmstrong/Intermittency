module

public import MatrixChaos.Frozen.Defs.tensorA

/-! # `aHat`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:24-29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `a := a(Ĉ)`. -/
noncomputable def aHat (d : ℕ) : ℝ := tensorA d (1 / 2) (1 / 2)

end MatrixChaos
