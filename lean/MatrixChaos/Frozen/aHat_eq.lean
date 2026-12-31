module

import MatrixChaos.Provider.aHat_eq
public import MatrixChaos.Frozen.Defs.aHat

/-! # `aHat_eq`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `01-statements.tex:29`: `a = d / (2 (d + 2))`. -/
theorem aHat_eq (hd : 2 ≤ d) : aHat d = d / (2 * ((d : ℝ) + 2)) :=
  by exact MatrixChaos.Provider.aHat_eq hd

end MatrixChaos
