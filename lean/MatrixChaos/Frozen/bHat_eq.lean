module

import MatrixChaos.Provider.bHat_eq
public import MatrixChaos.Frozen.Defs.bHat

/-! # `bHat_eq`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `01-statements.tex:29`: `b = 1 / (d + 2)`. -/
theorem bHat_eq (hd : 2 ≤ d) : bHat d = 1 / ((d : ℝ) + 2) :=
  by exact MatrixChaos.Provider.bHat_eq hd

end MatrixChaos
