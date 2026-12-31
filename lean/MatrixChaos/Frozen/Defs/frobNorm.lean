module

public import MatrixChaos.Frozen.Defs.frob

/-! # `frobNorm`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The Frobenius norm `|M|_F := (M : M)^{1/2}` (`01-statements.tex:10`). -/
noncomputable def frobNorm (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt (frob M M)

end MatrixChaos
