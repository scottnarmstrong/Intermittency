module

public import Mathlib.Probability.Independence.Basic

/-! # `aK`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:32`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `a_k := d k (d - k) / (2 (d - 1)(d + 2))` (e.akbk), for `0 ≤ k ≤ d`. -/
noncomputable def aK (d k : ℕ) : ℝ := d * k * ((d : ℝ) - k) / (2 * (d - 1) * (d + 2))

end MatrixChaos
