module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.SecondOrder.Crude.Chain
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Observations

/-! # Averaging a function of the ancestor cell -/

public section

open Homogenization AnomalousScaling

namespace IntermittentField

/-- Refining the lattice by `3^(k-n)` does not move a lattice point. -/
theorem osc_latticePt_scale {d : ℕ} {n k : ℤ} (hnk : n ≤ k) (v : Fin d → ℤ) :
    latticePt n (fun i ↦ (3 : ℤ) ^ (k - n).toNat * v i) = latticePt k v := by
  ext i
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hnk),
    ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel]

/-- The cells of scale `k` are the cells of scale `n` whose index is divisible by `3^(k-n)`. -/
@[expose] noncomputable def osc_coarseEquiv {d : ℕ} {n k l : ℤ} (hnk : n ≤ k) :
    cellIndex d k l ≃ subcubeIndex d n k l :=
  Equiv.ofBijective
    (fun z ↦ ⟨fun i ↦ (3 : ℤ) ^ (k - n).toNat * z.1 i,
      fun i ↦ dvd_mul_right _ _, by
        change latticePt n _ ∈ openCubeSet (originCube d l)
        rw [osc_latticePt_scale hnk]
        exact z.2⟩) (by
    constructor
    · intro u v huv
      apply Subtype.ext
      funext i
      have hi := congrFun (congrArg Subtype.val huv) i
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (3 : ℤ) ≠ 0)) hi
    · intro z
      choose q hq using z.2.1
      have hz : (fun i ↦ (3 : ℤ) ^ (k - n).toNat * q i) = z.1 := funext fun i ↦ (hq i).symm
      have hm : q ∈ cellIndex d k l := by
        change latticePt k q ∈ openCubeSet (originCube d l)
        rw [← osc_latticePt_scale hnk, hz]
        exact z.2.2
      exact ⟨⟨q, hm⟩, Subtype.ext hz⟩)

/-- The index of a cell of scale `k`, as a cell of scale `n`: multiplication by `3^(k-n)`. -/
theorem osc_coarseEquiv_apply_val {d : ℕ} {n k l : ℤ} (hnk : n ≤ k) (z : cellIndex d k l) :
    ((osc_coarseEquiv hnk z : subcubeIndex d n k l) : Fin d → ℤ) =
      fun i ↦ (3 : ℤ) ^ (k - n).toNat * z.1 i := rfl

/-- Averaging any function of the ancestor centre gives the uniform coarse-cell average. -/
theorem osc_cellAvg_ancestor {d : ℕ} {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l)
    (F : Vec d → ℝ) :
    (cellAvg (cellIndex d n l) fun y ↦ F (latticePt n (SecondOrder.soCentre n (k + 2) y))) =
      cellAvg (cellIndex d k l) fun z ↦ F (latticePt k z) := by
  classical
  let A := cellIndex d n l
  let B := cellIndex d k l
  let C := cellIndex d n k
  let D := subcubeIndex d n k l
  let u : B ≃ D := osc_coarseEquiv hnk
  let v : B × C ≃ A := (Equiv.prodCongr u (Equiv.refl C)).trans (Proof.blockCellEquiv hnk hkl)
  let : Fintype A := (finite_cellIndex d n l).fintype
  let : Fintype B := (finite_cellIndex d k l).fintype
  let : Fintype C := (finite_cellIndex d n k).fintype
  have hc : 0 < (Fintype.card C : ℝ) := by
    let : Nonempty C := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n k⟩⟩
    exact_mod_cast Fintype.card_pos (α := C)
  have hcentre (z : B × C) :
      SecondOrder.soCentre n (k + 2) (v z) = (u z.1).1 := by
    have hu := (u z.1).2.1
    have hv : (v z).1 = (u z.1).1 + z.2.1 :=
      Proof.blockCellEquiv_apply_val hnk hkl (u z.1, z.2)
    apply SecondOrder.soCentre_eq (by omega)
    · simpa only [add_sub_cancel_right] using hu
    · rw [hv, add_sub_cancel_left, add_sub_cancel_right]
      exact z.2.2
  have hval (z : B × C) :
      F (latticePt n (SecondOrder.soCentre n (k + 2) (v z))) = F (latticePt k z.1) := by
    rw [hcentre]
    exact congrArg F (osc_latticePt_scale hnk z.1.1)
  change cellAvg A _ = cellAvg B _
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  rw [← v.sum_comp, ← Fintype.card_congr v, Fintype.card_prod, Nat.cast_mul]
  simp_rw [hval]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm (Fintype.card B : ℝ), mul_div_mul_left _ _ hc.ne']

end IntermittentField
