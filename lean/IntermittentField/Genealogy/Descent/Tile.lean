module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.subcubeIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Frozen.cellOf_eq_of_mem
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # Cells, their ancestors `W_s(Q)` and tilings (`06:8`)

`descentCentre n s y` is the centre of `W_s(Q)`, `Q = 3^n y + □_n`: the centre of the cell of scale `s - 2`
containing `Q`. A cube of cells `𝒞_n(□_l)` is tiled by the cells `z + 𝒞_n(□_k)`, `z ∈ 3^k ℤ^d ∩ □_l`.
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The centre `z` of `W_s(Q) = z + □_s`, where `z + □_{s-2}` is the cell of scale `s - 2` containing the cell
`Q = 3^n y + □_n` (`06:8`). -/
@[expose] noncomputable def descentCentre (n s : ℤ) (y : Fin d → ℤ) : Vec d :=
  latticePt (s - 2) (cellOf (s - 2) (latticePt n y))

/-- A cell of `𝒞_n(x + □_k)` lies in `x + □_k`. -/
theorem gndesc_cube_subset_cell {n k : ℤ} (hn : n ≤ k) {x y : Fin d → ℤ}
    (hy : y - x ∈ cellIndex d n k) :
    cube (latticePt n y) n ⊆ cube (latticePt n x) k := by
  have := cube_add_cell_subset (latticePt n x) hn hy
  convert this using 2
  ext i
  simp [latticePt]
  ring

/-- The cells of a coarse cell `z + 𝒞_n(□_{s-2})` have `W_s(Q) = 3^n z + □_s`. -/
theorem gndesc_descentCentre_add {n s : ℤ} (hn : n ≤ s - 2) {z r : Fin d → ℤ}
    (hz : ∀ i, (3 : ℤ) ^ (s - 2 - n).toNat ∣ z i) (hr : r ∈ cellIndex d n (s - 2)) :
    descentCentre n s (z + r) = latticePt n z := by
  choose w hw using hz
  have hzw : latticePt n z = latticePt (s - 2) w := by
    ext i
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, hw i]
    push_cast
    rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
    ring_nf
  unfold descentCentre
  rw [hzw]
  congr 1
  refine cellOf_eq_of_mem (n := s - 2) (z := w) ?_
  rw [← hzw]
  have hsub := gndesc_cube_subset_cell hn (x := z) (y := z + r) (by simpa using hr)
  refine hsub (mem_cube_iff_norm_sub_lt.2 ?_)
  simp only [sub_self, norm_zero]
  positivity

/-- Every cell of `𝒞_n(□_l)` is a cell of some `z + 𝒞_n(□_k)`, `z ∈ 3^k ℤ^d ∩ □_l`. -/
theorem gndesc_decomp {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n l) :
    ∃ z ∈ subcubeIndex d n k l, ∃ r ∈ cellIndex d n k, y = z + r := by
  obtain ⟨⟨z, r⟩, h⟩ := (Proof.blockCellEquiv hnk hkl).surjective ⟨y, hy⟩
  exact ⟨z.1, z.2, r.1, r.2, by simpa using (congrArg Subtype.val h).symm⟩

/-- Cubes of a fixed centre increase with the scale. -/
theorem gndesc_cube_mono {x : Vec d} {k l : ℤ} (h : k ≤ l) : cube x k ⊆ cube x l :=
  TwoLevel.chainA_cube_subset x h

/-- A cell of `𝒞_n(□_l)` lies in its ancestor `W_s(Q)` for `n + 2 ≤ s ≤ l + 2`. -/
theorem gndesc_cube_subset_descentCentre {n s l : ℤ} (hn : n ≤ s - 2) (hs : s ≤ l + 2)
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d n l) :
    cube (latticePt n y) n ⊆ cube (descentCentre n s y) s := by
  obtain ⟨z, hz, r, hr, rfl⟩ := gndesc_decomp hn (by omega : s - 2 ≤ l) hy
  rw [gndesc_descentCentre_add hn hz.1 hr]
  have := gndesc_cube_subset_cell hn (x := z) (y := z + r) (by simpa using hr)
  exact this.trans (gndesc_cube_mono (by omega))

private theorem gndesc_card_eq {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) :
    Nat.card (cellIndex d n l) = Nat.card (subcubeIndex d n k l) * Nat.card (cellIndex d n k) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Proof.blockCellEquiv hnk hkl)).symm

private theorem gndesc_card_pos (n k : ℤ) : 0 < Nat.card (cellIndex d n k) := by
  have := (finite_cellIndex d n k).to_subtype
  exact Nat.card_pos_iff.2 ⟨⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n k⟩⟩, this⟩

/-- The cells `𝒞_n(□_l)` are tiled by `z + 𝒞_n(□_k)`, `z ∈ 3^k ℤ^d ∩ □_l`: if `e` is invariant under these
translations, its average over `𝒞_n(□_l)` is its average over `𝒞_n(□_k)`. -/
theorem gndesc_avg_tile {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) (e : (Fin d → ℤ) → ℝ≥0∞)
    (he : ∀ z ∈ subcubeIndex d n k l, ∀ r ∈ cellIndex d n k, e (z + r) = e r) :
    (Nat.card (cellIndex d n l) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d n l, e y =
      (Nat.card (cellIndex d n k) : ℝ≥0∞)⁻¹ * ∑ᶠ r : cellIndex d n k, e r := by
  have hfC : ∀ k', Finite (cellIndex d n k') := fun k' ↦ (finite_cellIndex d n k').to_subtype
  have hfZ : Finite (subcubeIndex d n k l) :=
    ((finite_cellIndex d n l).subset fun z hz ↦ hz.2).to_subtype
  have := hfC l
  have := hfC k
  have := Fintype.ofFinite (cellIndex d n l)
  have := Fintype.ofFinite (cellIndex d n k)
  have := Fintype.ofFinite (subcubeIndex d n k l)
  have hZpos : 0 < Nat.card (subcubeIndex d n k l) :=
    Nat.card_pos_iff.2 ⟨⟨⟨0, fun i ↦ dvd_zero _, Proof.recurrence_zero_mem_cellIndex d n l⟩⟩, hfZ⟩
  have hCpos := gndesc_card_pos (d := d) n k
  simp only [finsum_eq_sum_of_fintype]
  have hsum : ∑ y : cellIndex d n l, e y =
      Nat.card (subcubeIndex d n k l) * ∑ r : cellIndex d n k, e r := by
    rw [← (Equiv.sum_comp (Proof.blockCellEquiv hnk hkl) fun y : cellIndex d n l ↦ e y)]
    simp only [Proof.blockCellEquiv_apply_val, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun (z : subcubeIndex d n k l) _ ↦
      Finset.sum_congr rfl fun (r : cellIndex d n k) _ ↦ he z z.2 r r.2]
    simp [Finset.sum_const, Nat.card_eq_fintype_card]
  rw [hsum, gndesc_card_eq hnk hkl, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simpa using hZpos.ne'))
    (Or.inl (by simp))]
  have hZ0 : (Nat.card (subcubeIndex d n k l) : ℝ≥0∞) ≠ 0 := by simpa using hZpos.ne'
  have hZt : (Nat.card (subcubeIndex d n k l) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc _ = ((Nat.card (subcubeIndex d n k l) : ℝ≥0∞)⁻¹ * Nat.card (subcubeIndex d n k l)) *
        ((Nat.card (cellIndex d n k) : ℝ≥0∞)⁻¹ * ∑ r : cellIndex d n k, e r) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hZ0 hZt, one_mul]

end IntermittentField
