module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Variance.Main.Cells
public import ScalarMultifractal.Thin.Block.Tiles
import AnomalousScaling.Prelim.CountGeo.Whitney
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Variance.Main.Child

/-! # The cells of a block and of its tiles (Lemma 9.6)

The cells of scale `n` of a cube of scale `r` are the cells of scale `n` of its cells of scale `k`; the
index `crvar2Fine n k c a` is the cell `a` of the tile `c`. -/

public section

open Homogenization AnomalousScaling IntermittentField

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ}

/-- The cell `a` of the tile `c` is a cell of the block. -/
theorem fine_mem {n k r : ℤ} (hnk : n ≤ k) (hkr : k ≤ r) {c a : Fin d → ℤ}
    (hc : c ∈ cellIndex d k r) (ha : a ∈ cellIndex d n k) : crvar2Fine n k c a ∈ cellIndex d n r := by
  rw [← crvar2Equiv_val hnk hkr (⟨c, hc⟩, ⟨a, ha⟩)]
  exact Subtype.property _

/-- Each cell of the block is a cell of a tile. -/
theorem exists_fine {n k r : ℤ} (hnk : n ≤ k) (hkr : k ≤ r) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n r) :
    ∃ c ∈ cellIndex d k r, ∃ a ∈ cellIndex d n k, crvar2Fine n k c a = y := by
  obtain ⟨⟨c, a⟩, h⟩ := (crvar2Equiv hnk hkr).surjective ⟨y, hy⟩
  exact ⟨c.1, c.2, a.1, a.2, by rw [← crvar2Equiv_val hnk hkr (c, a), h]⟩

/-- The tile and the position in the tile are determined by the cell. -/
theorem fine_inj {n k r : ℤ} (hnk : n ≤ k) (hkr : k ≤ r) {c a c' a' : Fin d → ℤ}
    (hc : c ∈ cellIndex d k r) (ha : a ∈ cellIndex d n k) (hc' : c' ∈ cellIndex d k r)
    (ha' : a' ∈ cellIndex d n k) (h : crvar2Fine n k c a = crvar2Fine n k c' a') : c = c' ∧ a = a' := by
  have := (crvar2Equiv hnk hkr).injective (a₁ := (⟨c, hc⟩, ⟨a, ha⟩)) (a₂ := (⟨c', hc'⟩, ⟨a', ha'⟩))
    (Subtype.ext (by rw [crvar2Equiv_val, crvar2Equiv_val]; exact h))
  exact ⟨congrArg (fun z ↦ z.1.1) this, congrArg (fun z ↦ z.2.1) this⟩

/-- The centre of the tile which contains a cell. -/
theorem latticePt_soCentre_fine {n k : ℤ} (hnk : n ≤ k) (c : Fin d → ℤ) {a : Fin d → ℤ}
    (ha : a ∈ cellIndex d n k) :
    latticePt n (SecondOrder.soCentre n (k + 2) (crvar2Fine n k c a)) = latticePt k c := by
  have h : SecondOrder.soCentre n (k + 2) (crvar2Fine n k c a) = (3 : ℤ) ^ (k - n).toNat • c := by
    refine SecondOrder.soCentre_eq (by omega) (fun i ↦ ?_) ?_
    · rw [add_sub_cancel_right]
      exact dvd_mul_right _ _
    · rwa [crvar2Fine, add_sub_cancel_left, add_sub_cancel_right]
  rw [h, crvar2_latticePt_smul hnk]

/-- `cube_add_cell_subset` with the centre of the cell written as a lattice point. -/
theorem cube_cell_subset (x : Vec d) {n k : ℤ} (hnk : n ≤ k) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n k) : cube (x + latticePt n y) n ⊆ cube x k :=
  cube_add_cell_subset x hnk hy

/-- A cube of a larger scale centred at a cell of a tile: if `a` is a cell of scale `n` of the cube of
scale `m` and `3^m + 3^j ≤ 3^k`, then the cube of scale `j` about the centre of `a` is in `□_k`. -/
theorem cube_middle_subset (x : Vec d) {n m j k : ℤ} (hm : m < k) (hj : j < k) {a : Fin d → ℤ}
    (ha : a ∈ cellIndex d n m) : cube (x + latticePt n a) j ⊆ cube x k := by
  intro p hp
  have ha' : latticePt n a ∈ cube (0 : Vec d) m := mem_cellIndex_iff_cube.1 ha
  rw [gndesc_mem_cube_iff] at hp ha' ⊢
  intro i
  have h₁ := hp i
  have h₂ := ha' i
  have h3 (l : ℤ) (hl : l < k) : (3 : ℝ) ^ l ≤ 3 ^ k / 3 := by
    rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h4 := h3 m hm
  have h5 := h3 j hj
  have h6 : (0 : ℝ) < 3 ^ k := by positivity
  simp only [Pi.add_apply, Pi.zero_apply, sub_zero, abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h4, h5, h6]

end ScalarMultifractal.Thin.Block
