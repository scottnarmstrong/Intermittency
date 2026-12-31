module

public import QuenchedIntermittency.Frozen.Defs.lowFarIndex

/-! # `lowFarRegion`

Source: *Quenched intermittency*, `sections/04-window.tex:24-28`. -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `𝒪^far_{Q,J}` (e.win.far): the union of the far cells. -/
def lowFarRegion (l : ℤ) (zQ uJ : Fin d → ℤ) : Set (Vec d) :=
  ⋃ u ∈ lowFarIndex l zQ uJ, cube (latticePt (l - 5) u) (l - 5)

end QuenchedIntermittency
