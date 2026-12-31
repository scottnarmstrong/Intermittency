module

public import MatrixChaos.Frozen.Defs.tensorAExp

/-! # `chatAExp`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:24-29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `A_d(p) := A_Ĉ(p)`. -/
noncomputable def chatAExp (d : ℕ) (p : ℝ) : ℝ := tensorAExp d (1 / 2) (1 / 2) p

end MatrixChaos
