module

import ScalarMultifractal.Provider.cubeCells_nonempty
public import AnomalousScaling.Model.Core.Facts
public import ScalarMultifractal.Frozen.Defs.cubeCells

/-! # `cubeCells_nonempty`

Source: *The multifractal structure*, `sections/01-setting.tex:24-28`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- The cell family `𝒞_n(V)` is nonempty: it contains the cell of index `0`, the centre cell of `V`
(this is a condition in the definition of `partitionExponent` in *Matrix multiplicative chaos*). -/
theorem cubeCells_nonempty (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) : (cubeCells z k n h).Nonempty :=
  by exact ScalarMultifractal.Provider.cubeCells_nonempty z k n h

end

end ScalarMultifractal
