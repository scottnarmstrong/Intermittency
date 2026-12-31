module

import MatrixChaos.Provider.symTracelessPart_skewPart_spec
public import MatrixChaos.Frozen.Defs.symTracelessPart
public import MatrixChaos.Frozen.Defs.skewPart

/-! # `symTracelessPart_skewPart_spec`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The source's characterization of `S_M`, `Ω_M` (`01-statements.tex:10`):
`M = d⁻¹ (tr M) Id + S_M + Ω_M` with `S_M` symmetric of trace zero and `Ω_M` skew-symmetric, and
this decomposition is unique. This is the characterization of the two definitions above by explicit
formulas. -/
theorem symTracelessPart_skewPart_spec (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) :
    (M = (M.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ) + symTracelessPart M + skewPart M ∧
      (symTracelessPart M)ᵀ = symTracelessPart M ∧ (symTracelessPart M).trace = 0 ∧
      (skewPart M)ᵀ = -skewPart M) ∧
    ∀ S W : Matrix (Fin d) (Fin d) ℝ, Sᵀ = S → S.trace = 0 → Wᵀ = -W →
      M = (M.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ) + S + W →
      S = symTracelessPart M ∧ W = skewPart M :=
  by exact MatrixChaos.Provider.symTracelessPart_skewPart_spec hd M

end MatrixChaos
