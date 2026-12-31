module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.subcube_subset_cube
import IntermittentField.Block.Objects.Measurable

/-! # Cell matrices of a coarse cube are measurable for its past σ-algebra

The average of a field over a cell inside `I'_i` is measurable for `sigmaLE M L' I'_i`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

/-- The cell matrix of a cell `y` of scale `s` in the cube of centre `3^s x` and scale `L'`. -/
theorem dc_measurable_cubeMatrix_cell {d : ℕ} [NeZero d] (M : ABKModel d) {s L' : ℤ}
    (hs : s + 2 ≤ L') {x y : Fin d → ℤ} (hy : y - x ∈ cellIndex d s (L' - 2)) :
    Measurable[sigmaLE M L' (cube (latticePt s x) L')]
      (cubeMatrix M.nu_pos L' (latticePt s x) (cube (latticePt s y) s)) := by
  have hv : y - x ∈ subcubeIndex d s (s + 2 - 2) (L' - 2) :=
    ⟨fun i ↦ by simp, hy⟩
  obtain ⟨hm, hsub, -⟩ := subcube_subset_cube (le_add_of_nonneg_right (by norm_num)) hs hv
  exact bkobj_measurable_cubeMatrix_sigmaLE M L' _ hm hsub

end IntermittentField
