module

public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.pairCells

/-! # `grandCell` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The cell matrix `Q_{W'_i,y}` of the grandchild. -/
def grandCell (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Mat d :=
  haveI := neZero_of_model M
  cellMatrix M.nu_pos hs.1 y.2 ω

end

end AnomalousScaling
