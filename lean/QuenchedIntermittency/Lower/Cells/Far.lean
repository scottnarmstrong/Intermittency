module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Root.Defs.Windows
public import IntermittentField.Frozen.Defs.cubeMatrix
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Frozen.Defs.lowFarRegion

/-! # Far cells of a window (`04-window.tex:25-31` and `05-lower.tex:20`)

In the proof of Theorem 3.1 a cell `Q` of scale `l` is the cube `cube (latticePt l zQ) l`, its window
is `W_Q = x_Q + □_{l+2}` (scale `l + 2`, inner cube `Q`), and the cells of scale `l - 5` in `Q` are
the cubes `cube (latticePt (l-5) u) (l-5)`, `u ∈ ℤ^d`. `lowFarIndex` is `𝒦^far_{Q,J}` of (e.win.far)
with `J` the cell of index `uJ` (the condition `|x_K - x_J|_∞ ≥ 46 · 3^{l-5}` is `|u - uJ|_∞ ≥ 46`),
`lowFarRegion` is `𝒪^far_{Q,J}` and `lowCellMoment` is the average over the cells of scale `n` of
a union of cells of `|B_{V,Q'} ζ|^p`, the form of the statement of `lower_bound_interior`; with
`V = x_Q + □_{l+2}` it is `Y^far_{W_Q,J}(ζ)` of (e.win.Y). -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The window `w_K = (Id, x_K, l - 3)` of the cell `K` of scale `l - 5` and index `u`
(`05-lower.tex:20`); its inner cube is `K`. -/
noncomputable def lowWindow (l : ℤ) (u : Fin d → ℤ) : Window d where
  rot := 1
  centre := latticePt (l - 5) u
  scale := l - 3
  centre_mem := ⟨u, by rw [latticePt, show l - 3 - 2 = l - 5 by ring]⟩

end QuenchedIntermittency
