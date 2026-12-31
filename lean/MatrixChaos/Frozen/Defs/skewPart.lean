module

public import Mathlib.Probability.IdentDistrib

/-! # `skewPart`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The skew-symmetric part `Ω_M` in `M = d⁻¹ (tr M) Id + S_M + Ω_M` (`01-statements.tex:10`). -/
noncomputable def skewPart (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

end MatrixChaos
