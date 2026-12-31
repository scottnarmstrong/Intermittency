module

public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.pairCells
public import AnomalousScaling.Frozen.sub_mem_cellIndex

/-! # `parentCell` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The cell matrix `Q_{□_m,y}` at a cell `y` of the pair `i`. -/
def parentCell (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Mat d :=
  haveI := neZero_of_model M
  cellMatrix M.nu_pos (by omega : n + 2 ≤ m)
    (sub_mem_cellIndex (x := 0) (by omega) (sub_mem_cellIndex (by omega) y.2 i.2.2)
      (by simpa using i.2.1)) ω

end

end AnomalousScaling
