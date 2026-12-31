module

public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Frozen.sub_mem_cellIndex
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Tactic.Linarith

/-! # Cell partitions for the recurrence

The coarse centre and the fine offset are the quotient and the balanced
remainder in each lattice coordinate.
-/

public section

open Homogenization

namespace AnomalousScaling.Proof

private theorem mem_cellIndex_iff {d : ℕ} {n l : ℤ} (hnl : n ≤ l) (z : Fin d → ℤ) :
    z ∈ cellIndex d n l ↔ ∀ i, |2 * z i| < (3 : ℤ) ^ (l - n).toNat := by
  have hn : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hscale : (3 : ℝ) ^ l = (3 : ℝ) ^ n * (3 : ℝ) ^ (l - n).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hnl),
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel]
  rw [cellIndex, Set.mem_ofPred, mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i ↦ ?_
  rw [neg_mul, ← abs_lt, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hn, hscale,
    mul_left_comm (1 / 2 : ℝ), mul_lt_mul_iff_right₀ hn]
  rw [← Int.cast_lt (R := ℝ)]
  push_cast
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro h <;> linarith only [h]

private theorem balanced_split (a b z : ℤ) (ha : 0 < a) (haodd : Odd a) (hbodd : Odd b)
    (hz : |2 * z| < a * b) :
    ∃ q r : ℤ, z = a * q + r ∧ |2 * q| < b ∧ |2 * r| < a := by
  let c := a / 2
  let q := (z + c) / a
  let r := (z + c) % a - c
  have hqr : z = a * q + r := by
    dsimp [q, r]
    have := Int.mul_ediv_add_emod (z + c) a
    omega
  have hr : |2 * r| < a := by
    have hc : 2 * c + 1 = a := by
      have := Int.odd_iff.mp haodd
      dsimp [c]
      omega
    have hlo := Int.emod_nonneg (z + c) ha.ne'
    have hhi := Int.emod_lt_of_pos (z + c) ha
    rw [abs_lt]
    dsimp [r]
    omega
  have hq : |2 * q| < b := by
    have hz' := abs_lt.mp hz
    have hr' := abs_lt.mp hr
    rw [abs_lt]
    have hbmod := Int.odd_iff.mp hbodd
    have he : a * (2 * q) = 2 * z - 2 * r := by rw [hqr]; ring
    constructor
    · by_contra! h
      have h' := mul_le_mul_of_nonneg_left (show 2 * q ≤ -b - 1 by omega) ha.le
      rw [he, show -b - 1 = -(b + 1) by omega, mul_neg, mul_add, mul_one] at h'
      omega
    · by_contra! h
      have h' := mul_le_mul_of_nonneg_left (show b + 1 ≤ 2 * q by omega) ha.le
      rw [he, mul_add, mul_one] at h'
      omega
  exact ⟨q, r, hqr, hq, hr⟩

private theorem balanced_split_unique {a q r q' r' : ℤ} (ha : 0 < a)
    (hr : |2 * r| < a) (hr' : |2 * r'| < a) (he : a * q + r = a * q' + r') :
    q = q' ∧ r = r' := by
  have hd : a * (q - q') = r' - r := by rw [mul_sub]; omega
  have habs : |r' - r| < a := by
    obtain ⟨hl, hh⟩ := abs_lt.mp hr
    obtain ⟨hl', hh'⟩ := abs_lt.mp hr'
    exact abs_lt.mpr ⟨by omega, by omega⟩
  rw [← hd, abs_mul, abs_of_pos ha] at habs
  have hq : q = q' := by
    have := lt_of_mul_lt_mul_left (show a * |q - q'| < a * 1 by simpa only [mul_one]) ha.le
    have hzero := abs_nonneg (q - q')
    have : |q - q'| = 0 := by omega
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  exact ⟨hq, by rw [hq] at he; omega⟩

/-- A centre on the coarse lattice and a fine offset specify exactly one fine cell. -/
noncomputable def blockCellEquiv {d : ℕ} {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) :
    subcubeIndex d n k l × cellIndex d n k ≃ cellIndex d n l := by
  classical
  let a : ℤ := 3 ^ (k - n).toNat
  let b : ℤ := 3 ^ (l - k).toNat
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a * b = (3 : ℤ) ^ (l - n).toNat := by
    dsimp [a, b]
    rw [← pow_add]
    congr 1
    omega
  refine Equiv.ofBijective
    (fun vr ↦ ⟨vr.1.1 + vr.2.1, by
      have h := sub_mem_cellIndex (x := 0) (v := vr.1.1) (w := vr.1.1 + vr.2.1) hkl
        (by simpa only [add_sub_cancel_left] using vr.2.2)
        (by simpa only [sub_zero] using vr.1.2)
      simpa only [sub_zero] using h⟩) ?_
  constructor
  · intro vr vr' he
    have hval := congrArg Subtype.val he
    have hco (u : subcubeIndex d n k l) (i : Fin d) : a ∣ u.1 i := u.2.1 i
    have hr (u : cellIndex d n k) (i : Fin d) : |2 * u.1 i| < a :=
      (mem_cellIndex_iff hnk u.1).mp u.2 i
    have hcoord (i : Fin d) : vr.1.1 i = vr'.1.1 i ∧ vr.2.1 i = vr'.2.1 i := by
      obtain ⟨q, hq⟩ := hco vr.1 i
      obtain ⟨q', hq'⟩ := hco vr'.1 i
      have hh := congrFun hval i
      change vr.1.1 i + vr.2.1 i = vr'.1.1 i + vr'.2.1 i at hh
      rw [hq, hq'] at hh
      obtain ⟨heq, her⟩ := balanced_split_unique ha (hr vr.2 i) (hr vr'.2 i) hh
      exact ⟨by rw [hq, hq', heq], her⟩
    exact Prod.ext (Subtype.ext (funext fun i ↦ (hcoord i).1))
      (Subtype.ext (funext fun i ↦ (hcoord i).2))
  · intro z
    have hz (i : Fin d) : |2 * z.1 i| < a * b :=
      hab.symm ▸ (mem_cellIndex_iff (hnk.trans hkl) z.1).mp z.2 i
    have haodd : Odd a := (show Odd (3 : ℤ) by decide).pow
    have hbodd : Odd b := (show Odd (3 : ℤ) by decide).pow
    choose q r hsum hq hr using fun i ↦ balanced_split a b (z.1 i) ha haodd hbodd (hz i)
    let v : Fin d → ℤ := fun i ↦ a * q i
    have hv : v ∈ subcubeIndex d n k l := by
      refine ⟨fun i ↦ dvd_mul_right a (q i), (mem_cellIndex_iff (hnk.trans hkl) v).2 fun i ↦ ?_⟩
      rw [← hab]
      change |2 * (a * q i)| < a * b
      rw [mul_left_comm, abs_mul, abs_of_pos ha]
      exact mul_lt_mul_of_pos_left (hq i) ha
    exact ⟨(⟨v, hv⟩, ⟨r, (mem_cellIndex_iff hnk r).2 hr⟩),
      Subtype.ext (funext fun i ↦ (hsum i).symm)⟩

@[simp]
theorem blockCellEquiv_apply_val {d : ℕ} {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l)
    (vr : subcubeIndex d n k l × cellIndex d n k) :
    ((blockCellEquiv hnk hkl vr).1 : Fin d → ℤ) = vr.1.1 + vr.2.1 := by rw [blockCellEquiv]; rfl

/-- The two nested subdivisions give a disjoint enumeration of the parent's cells. -/
noncomputable def pairCellEquiv {d : ℕ} {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) :
    (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) ≃ cellIndex d n (m - 2) := by
  let outer := blockCellEquiv (d := d) (n := n) (k := L - 2) (l := m - 2)
    (by omega) (by omega)
  let inner := blockCellEquiv (d := d) (n := n) (k := L' - 2) (l := L - 2)
    (by omega) (by omega)
  let split : (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) ≃
      subcubeIndex d n (L - 2) (m - 2) ×
        (subcubeIndex d n (L' - 2) (L - 2) × cellIndex d n (L' - 2)) :=
    { toFun := fun iy ↦ (⟨iy.1.1.1, iy.1.2.1⟩,
        ⟨iy.1.1.2 - iy.1.1.1, iy.1.2.2⟩, ⟨iy.2.1 - iy.1.1.2, iy.2.2⟩)
      invFun := fun z ↦
        ⟨⟨(z.1.1, z.1.1 + z.2.1.1), z.1.2, by
          change z.1.1 + z.2.1.1 - z.1.1 ∈ subcubeIndex d n (L' - 2) (L - 2)
          simpa only [add_sub_cancel_left] using z.2.1.2⟩,
        ⟨(z.1.1 + z.2.1.1) + z.2.2.1, by
          change (z.1.1 + z.2.1.1) + z.2.2.1 - (z.1.1 + z.2.1.1) ∈
            cellIndex d n (L' - 2)
          simpa only [add_sub_cancel_left] using z.2.2.2⟩⟩
      left_inv := by
        rintro ⟨⟨⟨z, z'⟩, hz⟩, y, hy⟩
        have h : z + (z' - z) = z' := add_sub_cancel _ _
        simp [h, Subtype.heq_iff_coe_eq]
      right_inv := by
        rintro ⟨⟨z, hz⟩, ⟨w, hw⟩, ⟨v, hv⟩⟩
        simp only [add_sub_cancel_left] }
  exact split.trans ((Equiv.prodCongr (Equiv.refl _) inner).trans outer)

/-- This enumeration preserves the fine cell centre. -/
theorem pairCellEquiv_apply_val {d : ℕ} {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (iy : Σ i : pairIndex d n L' L m, pairCells d n L' i.1) :
    (pairCellEquiv hs iy).1 = iy.2.1 := by
  rw [pairCellEquiv]
  simp only [Equiv.trans_apply, blockCellEquiv_apply_val]
  change iy.1.1.1 + ((iy.1.1.2 - iy.1.1.1) + (iy.2.1 - iy.1.1.2)) = iy.2.1
  abel

/-- Translation identifies a pair's fine offsets with the centred cell index. -/
@[expose] noncomputable def pairCellOffsetEquiv {d : ℕ} {n L' : ℤ} (i : (Fin d → ℤ) × (Fin d → ℤ)) :
    pairCells d n L' i ≃ cellIndex d n (L' - 2) where
  toFun y := ⟨y.1 - i.2, y.2⟩
  invFun y := ⟨i.2 + y.1, by change i.2 + y.1 - i.2 ∈ cellIndex d n (L' - 2); simpa only [add_sub_cancel_left] using y.2⟩
  left_inv y := Subtype.ext (add_sub_cancel _ _)
  right_inv y := Subtype.ext (add_sub_cancel_left _ _)

/-- Both indices of a pair are taken from finite lattice boxes. -/
theorem finite_pairIndex (d : ℕ) (n L' L m : ℤ) : Finite (pairIndex d n L' L m) := by
  let : Finite (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).to_subtype
  let : Finite (cellIndex d n (L - 2)) := (finite_cellIndex d n (L - 2)).to_subtype
  let f (i : pairIndex d n L' L m) :
      cellIndex d n (m - 2) × cellIndex d n (L - 2) :=
    (⟨i.1.1, i.2.1.2⟩, ⟨i.1.2 - i.1.1, i.2.2.2⟩)
  refine Finite.of_injective f fun i j h ↦ Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (fun z ↦ z.1.1) h
  · have hfirst : i.1.1 = j.1.1 := congrArg (fun z ↦ z.1.1) h
    have hdiff : i.1.2 - i.1.1 = j.1.2 - j.1.1 := congrArg (fun z ↦ z.2.1) h
    rwa [hfirst, sub_left_inj] at hdiff

/-- Each pair contains the same finite number of fine cells. -/
theorem finite_pairCells {d : ℕ} {n L' : ℤ} (i : (Fin d → ℤ) × (Fin d → ℤ)) :
    Finite (pairCells d n L' i) := by
  let : Finite (cellIndex d n (L' - 2)) := (finite_cellIndex d n (L' - 2)).to_subtype
  exact Finite.of_injective _ (pairCellOffsetEquiv i).injective

/-- Averaging over the two nested subdivisions equals averaging over the parent. -/
theorem pairCellAvg_reindex {d : ℕ} {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (f : cellIndex d n (m - 2) → ℝ) :
    pairCellAvg (fun i y ↦ f (pairCellEquiv hs ⟨i, y⟩)) = cellAvg _ f := by
  classical
  let : Fintype (pairIndex d n L' L m) := @Fintype.ofFinite _ (finite_pairIndex d n L' L m)
  let (i : pairIndex d n L' L m) : Fintype (pairCells d n L' i.1) :=
    @Fintype.ofFinite _ (finite_pairCells i.1)
  let : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
  let _ : Fintype (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) := Sigma.instFintype
  simp only [pairCellAvg, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    ← Fintype.sum_sigma']
  congr 1
  · exact (pairCellEquiv hs).sum_comp f
  · rw [← Nat.cast_sum, ← Fintype.card_sigma, Fintype.card_congr (pairCellEquiv hs)]

/-- The arithmetic mean of the per-pair cell averages. -/
theorem pairCellAvg_eq_pairAvg {d : ℕ} {n L' L m : ℤ}
    (f : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ) :
    pairCellAvg f = (∑ᶠ i, cellAvg _ (f i)) / Nat.card (pairIndex d n L' L m) := by
  classical
  let : Fintype (pairIndex d n L' L m) := @Fintype.ofFinite _ (finite_pairIndex d n L' L m)
  have he (i : pairIndex d n L' L m) :
      Nat.card (pairCells d n L' i.1) = Nat.card (cellIndex d n (L' - 2)) :=
    Nat.card_congr (pairCellOffsetEquiv i.1)
  simp only [pairCellAvg, cellAvg, he, finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card (α := pairIndex d n L' L m),
    ← Finset.sum_div, div_div, mul_comm]

end AnomalousScaling.Proof
