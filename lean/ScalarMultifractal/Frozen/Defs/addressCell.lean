module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf

/-! # `addressCell`

Source: *The multifractal structure*, `sections/10-typical.tex:30, sections/02-results.tex:305`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- The cell `Q_n(x) = 3^{−n} z + □_{−n}` of scale `−n` containing `x` (`10-typical.tex:30`), `z` *The intermittent
field*'s `cellOf (−n) x`, for `x` in some open cell of scale `−n` (the domain of the source; on a face no open cell
contains `x`). It is then the only cell of that scale containing `x` (`cellOf_eq_of_mem`). -/
@[expose] def addressCell (n : ℕ)
    (x : {x : Vec d // ∃ z : Fin d → ℤ, x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))}) :
    Set (Vec d) :=
  cube (latticePt (-(n : ℤ)) (cellOf (-(n : ℤ)) x.1)) (-(n : ℤ))

end

end ScalarMultifractal
