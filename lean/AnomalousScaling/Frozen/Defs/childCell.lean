module

public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.pairCells
public import AnomalousScaling.Frozen.sub_mem_cellIndex

/-! # `childCell` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The cell matrix `Q_{W_z,y}` of the child. -/
def childCell (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Mat d :=
  haveI := neZero_of_model M
  cellMatrix M.nu_pos (by omega : n + 2 ≤ L) (sub_mem_cellIndex (by omega) y.2 i.2.2) ω

end

end AnomalousScaling
