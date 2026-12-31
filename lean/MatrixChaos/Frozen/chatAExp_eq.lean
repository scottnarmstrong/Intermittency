module

import MatrixChaos.Provider.chatAExp_eq
public import MatrixChaos.Frozen.Defs.chatAExp

/-! # `chatAExp_eq`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `01-statements.tex:29`: `A_d(p) = p (p + d) / (2 (d + 2))`. -/
theorem chatAExp_eq (hd : 2 ≤ d) (p : ℝ) : chatAExp d p = p * (p + d) / (2 * ((d : ℝ) + 2)) :=
  by exact MatrixChaos.Provider.chatAExp_eq hd p

end MatrixChaos
