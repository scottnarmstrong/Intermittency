module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `spectraB`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:478`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `B := (d + 2) v / 4` (`01-statements.tex:478`). -/
noncomputable def spectraB (d : ℕ) (v : ℝ) : ℝ := (d + 2) * v / 4

end MatrixChaos
