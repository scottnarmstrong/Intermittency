module

import MatrixChaos.Provider.chat_contract
public import MatrixChaos.Frozen.Defs.chat
public import Mathlib.Probability.IdentDistrib

/-! # `chat_contract`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 2.2(iii), (e.chat.contract): the contractions of `Ĉ`. -/
theorem chat_contract (hd : 2 ≤ d) :
    (∀ k l : Fin d, ∑ i, chat d i i k l = 0) ∧ (∀ i l : Fin d, ∑ j, chat d i j j l = 0) ∧
    (∀ j l : Fin d, ∑ i, chat d i j i l = if j = l then 1 else 0) ∧
    (∀ i k : Fin d, ∑ j, chat d i j k j = if i = k then 1 else 0) :=
  by exact MatrixChaos.Provider.chat_contract hd

end MatrixChaos
