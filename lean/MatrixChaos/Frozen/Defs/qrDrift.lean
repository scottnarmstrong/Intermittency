module

public import MatrixChaos.Frozen.Defs.spectraK

/-! # `qrDrift`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:478`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `ℓ_i := (k/2)(d + 1 - 2i)` for `i = 1, …, d`; with `i : Fin d` counted from `0`, this is
`(k/2)(d - 1 - 2i)` (`01-statements.tex:478`). -/
noncomputable def qrDrift (d : ℕ) (hd : 2 ≤ d) (v : ℝ) : Fin d → ℝ :=
  fun i => spectraK d hd v / 2 * ((d : ℝ) - 1 - 2 * (i : ℕ))

end MatrixChaos
