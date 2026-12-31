module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The cells of `□_{m-2}` (09:8)

Helper fact for `variance_cellAvg_le_inviscid`: the cells of `𝒞_n(□_{m-2})` lie in `□_m`.
-/

public section

open AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- The cells of `𝒞_n(□_{m-2})` lie in `□_m`. -/
theorem zllnV_cube_subset {n m : ℤ} (hnm : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) : cube (latticePt n y) n ⊆ cube 0 m := by
  have h := cube_add_cell_subset 0 (by omega : n ≤ m - 2) hy
  rw [zero_add] at h
  exact h.trans (compare_cube_mono 0 (by omega))

end IntermittentField
