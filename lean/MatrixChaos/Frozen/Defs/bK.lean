module

public import Mathlib.Probability.Independence.Basic

/-! # `bK`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:32`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `b_k := k (d - k) / ((d - 1)(d + 2))` (e.akbk), for `0 ≤ k ≤ d`. -/
noncomputable def bK (d k : ℕ) : ℝ := k * ((d : ℝ) - k) / ((d - 1) * (d + 2))

end MatrixChaos
