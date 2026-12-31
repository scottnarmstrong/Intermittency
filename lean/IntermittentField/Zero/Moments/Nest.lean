module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Translated.Cell

/-! # Cells of a separated pair lie in `□_{m-2}` (06:127)

If `p ∈ 𝒞_{n₁}(□_{m-2})` and `z ∈ 𝒞_{n₂}(□_{n₁})`, then the cell of scale `n₂` with index
`z + 3^{n₁-n₂} p` lies in `□_{m-2}`: it is the translate by `3^{n₁} p` of a cell of `□_{n₁}`. -/

public section

open Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

theorem zmom_cell_mem {n₁ n₂ m : ℤ} (hn : n₂ ≤ n₁) (h₁ : n₁ ≤ m - 2) {p z : Fin d → ℤ}
    (hp : p ∈ cellIndex d n₁ (m - 2)) (hz : z ∈ cellIndex d n₂ n₁) :
    z + (3 : ℤ) ^ (n₁ - n₂).toNat • p ∈ cellIndex d n₂ (m - 2) := by
  rw [← gndesc_cellIndex_eq (by omega : n₂ ≤ m - 2)]
  have hp' := gncells_cube_sub h₁ hp
  have hz' := gncells_cube_sub hn hz
  have key : (3 : ℝ) ^ n₂ * (((3 : ℤ) ^ (n₁ - n₂).toNat : ℤ) : ℝ) = 3 ^ n₁ := by
    have : (((3 : ℤ) ^ (n₁ - n₂).toNat : ℤ) : ℝ) = (3 : ℝ) ^ (n₁ - n₂) := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this, ← zpow_add₀ (by norm_num)]
    ring_nf
  intro x hx
  apply hp'
  rw [gndesc_mem_cube_iff] at hx ⊢
  have hzx : x - latticePt n₁ p ∈ cube (latticePt n₂ z) n₂ := by
    rw [gndesc_mem_cube_iff]
    intro i
    have := hx i
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Int.cast_add, Int.cast_mul] at this ⊢
    convert this using 2
    rw [← key]
    ring
  have := hz' hzx
  rw [gndesc_mem_cube_iff] at this
  intro i
  simpa using this i

end IntermittentField
