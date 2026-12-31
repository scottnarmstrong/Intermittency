module

public import MatrixChaos.Frozen.Defs.spectraB

/-! # `qrLevel`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:478`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `A(z) := d + B - 2 z_1` (`01-statements.tex:478`). -/
noncomputable def qrLevel (d : ℕ) [NeZero d] (v : ℝ) (z : Fin d → ℝ) : ℝ :=
  d + spectraB d v - 2 * z 0

end MatrixChaos
