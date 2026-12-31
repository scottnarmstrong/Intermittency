module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt

/-! # `lowFarIndex`

Source: *Quenched intermittency*, `sections/04-window.tex:24-28`. -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `𝒦^far_{Q,J}` (e.win.far) as the set of indices `u` of the cells of scale `l - 5` of `Q` at
`|·|_∞`-distance at least `46` (in units of the cell) from the cell `J` of index `uJ`. -/
def lowFarIndex (l : ℤ) (zQ uJ : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {u | latticePt (l - 5) u ∈ cube (latticePt l zQ) l ∧ ∃ i, 46 ≤ |u i - uJ i|}

end QuenchedIntermittency
