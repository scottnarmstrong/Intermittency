module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `spectraK`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:478`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `k := d v / (4 (d - 1))` (`01-statements.tex:478`). -/
noncomputable def spectraK (d : ℕ) (_hd : 2 ≤ d) (v : ℝ) : ℝ :=
  d * v / (4 * (d - 1))

end MatrixChaos
