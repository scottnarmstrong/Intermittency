module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `inviscidSpatialAvg`

Source: *Quenched intermittency*, `sections/01-statements.tex:73-77`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The spatial average at `ν = 0` (Definition 2.4(b), `01-statements.tex:77`): `(e.spatial.X)` formed with the
inviscid cell matrices `𝔹^{(m,0)}_Q` (*The intermittent field*'s `inviscidCellMatrix`, `e.inviscid.cells`). -/
@[expose] def inviscidSpatialAvg [NeZero d] (p : ℝ) (m n : ℤ) (_hl : n + 2 ≤ m) (ξ : Vec d)
    (ω : ℤ → ShellField d) : ℝ :=
  cellAvg (cellIndex d n (m - 2)) fun y ↦
    Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix m (latticePt n y) n ω) ξ) ^ p

end

end QuenchedIntermittency
