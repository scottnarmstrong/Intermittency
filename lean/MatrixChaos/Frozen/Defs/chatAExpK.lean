module

public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.bK

/-! # `chatAExpK`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:32`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `A_d^{(k)}(p) := a_k p + b_k p² / 2` (e.akbk). -/
noncomputable def chatAExpK (d k : ℕ) (p : ℝ) : ℝ := aK d k * p + bK d k / 2 * p ^ 2

end MatrixChaos
