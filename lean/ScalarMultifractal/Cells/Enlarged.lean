module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.Window.Objects
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Frozen.cubeCells_nonempty

/-! # The enlarged cells of the inner cube (Section 2)

Source: `sections/01-setting.tex:7, 24-28`. The cube `9Q` of a cell `Q` of `A_*` lies in `D`. -/

public section

open Homogenization AnomalousScaling

namespace ScalarMultifractal.Cells

variable {d : ℕ}

/-- The enlarged cells `9Q`, `Q` a cell of `A_*` of scale `-N ≤ -2`, lie in `D`; for `N = 2` the only one is `D`. -/
theorem enlarged_subset_unit {N : ℤ} (hN : 2 ≤ N) {y : Fin d → ℤ} (hy : y ∈ cellIndex d (-N) (-2)) :
    cube (latticePt (-N) y) (-N + 2) ⊆ cube 0 0 := by
  rcases hN.eq_or_lt with rfl | hN
  · rw [Fresh.cellIndex_self_eq_singleton, Set.mem_singleton_iff] at hy
    rw [hy, TwoLevel.latticePt_zero, neg_add_cancel]
  intro x hx
  have h : cube (latticePt (-N) y) (-N) ∈ cubeCells (0 : Fin d → ℤ) (-2) (-N) (by omega) :=
    mem_cubeCells.2 ⟨y, hy, by rw [TwoLevel.latticePt_zero, zero_add]⟩
  have h1 := subset_of_mem_cubeCells h (latticePt_mem_cube (-N) y)
  rw [TwoLevel.latticePt_zero] at h1
  rw [mem_cube_iff_norm_sub_lt] at hx h1 ⊢
  have h2 : (3 : ℝ) ^ (-N + 2) ≤ 3 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 := norm_add_le (x - latticePt (-N) y) (latticePt (-N) y - 0)
  rw [sub_add_sub_cancel] at h3
  norm_num at h1 h2 h3 ⊢
  linarith

end ScalarMultifractal.Cells
