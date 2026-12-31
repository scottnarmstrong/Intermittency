module

import MatrixChaos.Provider.tensorC_chat_eq_one_and_tensorH_chat_eq_zero
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.tensorH

/-! # `tensorC_chat_eq_one_and_tensorH_chat_eq_zero`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `01-statements.tex:29`: `c(Ĉ) = 1` and `h(Ĉ) = 0`. -/
theorem tensorC_chat_eq_one_and_tensorH_chat_eq_zero :
    tensorC (1 / 2) (1 / 2) = 1 ∧ tensorH (1 / 2) (1 / 2) = 0 :=
  by exact MatrixChaos.Provider.tensorC_chat_eq_one_and_tensorH_chat_eq_zero

end MatrixChaos
