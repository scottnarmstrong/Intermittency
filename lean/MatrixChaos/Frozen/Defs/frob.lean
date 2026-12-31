module

public import Mathlib.Probability.IdentDistrib

/-! # `frob`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The Frobenius pairing `M : N := tr(Mᵗ N)` (`01-statements.tex:10`). -/
noncomputable def frob (M N : Matrix (Fin d) (Fin d) ℝ) : ℝ := (Mᵀ * N).trace

end MatrixChaos
