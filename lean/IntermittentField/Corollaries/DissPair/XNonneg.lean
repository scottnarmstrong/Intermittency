module

public import IntermittentField.Corollaries.DissPair.Cell
import IntermittentField.Equipartition.EnergyMean
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The cell energies `e·𝕐_Q e` are nonnegative -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

noncomputable section

variable {d : ℕ}

theorem dpairX_nonneg [NeZero d] (M : ABKModel d) (m : ℤ) (e : Vec d) (ω : ℤ → ShellField d)
    {n' : ℤ} {y : Fin d → ℤ} (hn' : n' ≤ m - 2) (hy : y ∈ cellIndex d n' (m - 2)) :
    0 ≤ dpairX M m n' e y ω := by
  have hxP : cube (latticePt n' y) n' ⊆ cube 0 m := by
    have := (cube_cellPartition hn' 0).2.1 y hy
    simp only [zero_add] at this
    exact this.trans (compare_cube_mono 0 (by omega))
  exact equi_energy_nonneg M m n' (latticePt n' y) e hxP ω

end

end IntermittentField
