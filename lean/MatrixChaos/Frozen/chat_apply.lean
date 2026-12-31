module

import MatrixChaos.Provider.chat_apply
public import MatrixChaos.Frozen.Defs.chat

/-! # `chat_apply`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:27`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- (e.chat): the entries of `Ĉ`. -/
theorem chat_apply (hd : 2 ≤ d) (i j k l : Fin d) :
    chat d i j k l =
      (((d : ℝ) + 1) * (if i = k then 1 else 0) * (if j = l then 1 else 0)
        - (if i = l then 1 else 0) * (if j = k then 1 else 0)
        - (if i = j then 1 else 0) * (if k = l then 1 else 0)) / (((d : ℝ) - 1) * (d + 2)) :=
  by exact MatrixChaos.Provider.chat_apply hd i j k l

end MatrixChaos
