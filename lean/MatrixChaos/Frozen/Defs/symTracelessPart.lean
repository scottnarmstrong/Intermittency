module

public import Mathlib.Probability.IdentDistrib

/-! # `symTracelessPart`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The trace-free symmetric part `S_M` in `M = d⁻¹ (tr M) Id + S_M + Ω_M` (`01-statements.tex:10`). -/
noncomputable def symTracelessPart (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ) - (M.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ)

end MatrixChaos
