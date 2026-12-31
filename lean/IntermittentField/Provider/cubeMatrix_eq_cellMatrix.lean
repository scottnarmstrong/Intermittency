module

public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.eq_cubeMatrix_iff

/-! Proof of the theorem `IntermittentField.cubeMatrix_eq_cellMatrix` (`sections/01-statements.tex:46`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem cubeMatrix_eq_cellMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    cubeMatrix hν l (latticePt n z) (cube (latticePt n z') n) ω = cellMatrix hν hl hz ω :=
  (eq_cellMatrix_iff hν hl hz ω _).2 ((eq_cubeMatrix_iff _ _ _ _ (cube_isDomain _ n)
    (cell_subset_cube hl hz) _ _).1 rfl)

end IntermittentField.Provider
