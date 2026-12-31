module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Genealogy.Descent.Tile
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.SecondOrder.Slopes.Data

/-! # Grouping the cells of `𝒞_n(□_{l})` by the children of scale `k`

The cells of scale `n` of `□_l` are the cells `3^{k-n} I + r`, `I ∈ 𝒞_k(□_l)` a child and `r ∈ 𝒞_n(□_k)`
(`06-genealogy.tex:176`).
-/

public section

open Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- The `n`-lattice index of the cell `r` of the child `I` of scale `k`. -/
@[expose] def crvar2Fine (n k : ℤ) (I r : Fin d → ℤ) : Fin d → ℤ := (3 : ℤ) ^ (k - n).toNat • I + r

theorem crvar2_latticePt_smul {n k : ℤ} (hnk : n ≤ k) (I : Fin d → ℤ) :
    latticePt n ((3 : ℤ) ^ (k - n).toNat • I) = latticePt k I := by
  ext i
  simp only [latticePt, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
  ring_nf

/-- The children of scale `k` are the points of the coarse lattice in `subcubeIndex`. -/
@[expose] noncomputable def crvar2SubEquiv {n k l : ℤ} (hnk : n ≤ k) :
    cellIndex d k l ≃ subcubeIndex d n k l :=
  Equiv.ofBijective (fun I ↦ ⟨(3 : ℤ) ^ (k - n).toNat • I.1,
    fun i ↦ dvd_mul_right _ _, by
      have h : latticePt k I.1 ∈ openCubeSet (originCube d l) := I.2
      show latticePt n ((3 : ℤ) ^ (k - n).toNat • I.1) ∈ openCubeSet (originCube d l)
      rwa [crvar2_latticePt_smul hnk]⟩) (by
    refine ⟨fun I J h ↦ ?_, fun z ↦ ?_⟩
    · have h1 := congrArg Subtype.val h
      refine Subtype.ext (funext fun i ↦ ?_)
      have := congrFun h1 i
      simpa [(by positivity : (3 : ℤ) ^ (k - n).toNat ≠ 0)] using this
    · obtain ⟨hz1, hz2⟩ := z.2
      choose w hw using hz1
      refine ⟨⟨w, ?_⟩, Subtype.ext (funext fun i ↦ (hw i).symm)⟩
      have hzw : z.1 = (3 : ℤ) ^ (k - n).toNat • w := funext hw
      have h : latticePt n z.1 ∈ openCubeSet (originCube d l) := hz2
      rw [hzw, crvar2_latticePt_smul hnk] at h
      exact h)

/-- The cells of `𝒞_n(□_l)` as pairs (child of scale `k`, cell of the child). -/
noncomputable def crvar2Equiv {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) :
    cellIndex d k l × cellIndex d n k ≃ cellIndex d n l :=
  ((crvar2SubEquiv hnk).prodCongr (Equiv.refl _)).trans (Proof.blockCellEquiv hnk hkl)

theorem crvar2Equiv_val {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) (Ir : cellIndex d k l × cellIndex d n k) :
    ((crvar2Equiv hnk hkl Ir : cellIndex d n l) : Fin d → ℤ) = crvar2Fine n k Ir.1.1 Ir.2.1 := by
  simp [crvar2Equiv, crvar2SubEquiv, crvar2Fine]

/-- The average over the cells is the average over the children of the average over their cells. -/
theorem crvar2_cellAvg_group {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) (f : cellIndex d n l → ℝ) :
    cellAvg (cellIndex d n l) f = cellAvg (cellIndex d k l) fun I ↦
      cellAvg (cellIndex d n k) fun r ↦ f (crvar2Equiv hnk hkl (I, r)) := by
  have := (finite_cellIndex d n l).to_subtype
  have := (finite_cellIndex d k l).to_subtype
  have := (finite_cellIndex d n k).to_subtype
  have := Fintype.ofFinite (cellIndex d n l)
  have := Fintype.ofFinite (cellIndex d k l)
  have := Fintype.ofFinite (cellIndex d n k)
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have hc : (Fintype.card (cellIndex d n l) : ℝ) =
      Fintype.card (cellIndex d k l) * Fintype.card (cellIndex d n k) := by
    rw [← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr (crvar2Equiv hnk hkl).symm]
  rw [← Finset.sum_div, div_div, ← (crvar2Equiv hnk hkl).sum_comp f, Fintype.sum_prod_type, hc,
    mul_comm (Fintype.card (cellIndex d n k) : ℝ)]

theorem crvar2_zero_mem (n k : ℤ) : (0 : Fin d → ℤ) ∈ cellIndex d n k :=
  SecondOrder.so_zero_mem_cellIndex n k

/-- A cell average over a finite type is the mean of its terms. -/
theorem crvar2_cellAvg_eq {s : Set (Fin d → ℤ)} [Fintype s] (f : s → ℝ) :
    cellAvg s f = (Fintype.card s : ℝ)⁻¹ * ∑ i, f i := by
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, div_eq_inv_mul]

/-- The average of terms bounded by `B ≥ 0` is bounded by `B`. -/
theorem crvar2_abs_cellAvg_le {s : Set (Fin d → ℤ)} (hs : s.Finite) {f : s → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ y, |f y| ≤ B) : |cellAvg s f| ≤ B := by
  have := hs.to_subtype
  have := Fintype.ofFinite s
  rw [crvar2_cellAvg_eq, abs_mul, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos (Fintype.card s) with h0 | hpos
  · simp [h0, hB]
  have hc : (0 : ℝ) < Fintype.card s := by exact_mod_cast hpos
  calc (Fintype.card s : ℝ)⁻¹ * |∑ i, f i| ≤ (Fintype.card s : ℝ)⁻¹ * ∑ i : s, B :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ h i)) (by positivity)
    _ = B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne',
      one_mul]

end IntermittentField
