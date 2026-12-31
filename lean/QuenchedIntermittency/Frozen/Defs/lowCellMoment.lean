module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix

/-! # `lowCellMoment`

Source: *Quenched intermittency*, `sections/04-window.tex:28-31`. -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The average over the cells `Q' = y + □_n` with centre in the union of cells `O` of
`|𝔹_{V,Q'} ζ|^p`, for `V = x + □_s`. For `O = 𝒪^far_{Q,J}`, `V = x_Q + □_{l+2}` this is
`Y^far_{W_Q,J}(ζ)` of (e.win.Y). -/
noncomputable def lowCellMoment [NeZero d] {ν : ℝ} (hν : 0 < ν) (s : ℤ) (x : Vec d) (n : ℤ)
    (p : ℝ) (O : Set (Vec d)) (ω : ℤ → ShellField d) (ζ : Vec d) : ℝ :=
  cellAvg {z : Fin d → ℤ | latticePt n z ∈ O} fun z ↦
    Book.Ch02.vecNorm (matVecMul (cubeMatrix hν s x (cube (latticePt n z) n) ω) ζ) ^ p

end QuenchedIntermittency
