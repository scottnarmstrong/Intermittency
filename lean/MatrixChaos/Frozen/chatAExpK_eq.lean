module

import MatrixChaos.Provider.chatAExpK_eq
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.chatAExpK

/-! # `chatAExpK_eq`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:32`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- (e.akbk): `A_d^{(k)}(p) = k (d - k) / (d - 1) · A_d(p)` for `0 ≤ k ≤ d`. -/
theorem chatAExpK_eq (hd : 2 ≤ d) {k : ℕ} (hk : k ≤ d) (p : ℝ) :
    chatAExpK d k p = k * ((d : ℝ) - k) / ((d : ℝ) - 1) * chatAExp d p :=
  by exact MatrixChaos.Provider.chatAExpK_eq hd hk p

end MatrixChaos
