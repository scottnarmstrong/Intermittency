module

public import MatrixChaos.Frozen.Defs.tensorB

/-! # `bHat`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:24-29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `b := b(Ĉ)`. -/
noncomputable def bHat (d : ℕ) : ℝ := tensorB d (1 / 2)

end MatrixChaos
