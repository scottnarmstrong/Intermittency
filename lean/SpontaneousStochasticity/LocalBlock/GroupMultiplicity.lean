module

public import SpontaneousStochasticity.LocalBlock.GroupNeighbors
import SpontaneousStochasticity.LocalBlock.BoundaryGeometry
import SpontaneousStochasticity.LocalBlock.NeighborTranslation
import SpontaneousStochasticity.LocalBlock.NeighborCounts

/-! # Counting fine pairings once in an assigned group -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped _root_.Classical

private theorem localBlock_childCenter_fineLattice {d : ℕ} (m k : ℤ)
    (hk : 0 ≤ k) (l : Fin d → ℤ) :
    (3 : ℝ) ^ (m + k - 1) • (fun i => (l i : ℝ)) =
      ((3 : ℝ) ^ (m - 1) • fun i : Fin d => (((3 : ℤ) ^ k.toNat * l i : ℤ) : ℝ)) := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have he : m + k - 1 = m - 1 + k := by omega
  rw [he, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← zpow_natCast,
    Int.toNat_of_nonneg hk, mul_assoc]

private theorem localBlock_card_childIncidence {d : ℕ} (m k : ℤ) (hk : 0 ≤ k)
    (Z : Finset (Fin d → ℤ)) (y : Vec d) :
    let b := (3 : ℝ) ^ (m + k - 1)
    let z (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
    let a := (3 : ℝ) ^ m
    let r := (3 : ℝ) ^ (m + k)
    (Z.filter fun l => (openCube y a ∩ openCube (z l) r).Nonempty).card ≤ 7 ^ d := by
  classical
  intro b z a r
  let c (i : Fin d) : ℤ := ⌊y i / b⌋
  let S := (localBlock_parentGrid d 3).map (Equiv.addRight c).toEmbedding
  have hb : 0 < b := by dsimp only [b]; positivity
  have har : a ≤ r := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have he : r = 3 * b := by
    change (3 : ℝ) ^ (m + k) = 3 * (3 : ℝ) ^ (m + k - 1)
    calc
      _ = (3 : ℝ) ^ (m + k - 1 + 1) := by congr 1; omega
      _ = _ := by rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
  refine (Finset.card_le_card (t := S) ?_).trans_eq ?_
  · intro l hl
    obtain ⟨x, hx, hx'⟩ := (Finset.mem_filter.1 hl).2
    have hm (i : Fin d) : |(l i : ℝ) - y i / b| < 3 := by
      have h₁ := Set.mem_pi.1 hx i (Set.mem_univ _)
      have h₂ := Set.mem_pi.1 hx' i (Set.mem_univ _)
      change y i - a / 2 < x i ∧ x i < y i + a / 2 at h₁
      change b * (l i : ℝ) - r / 2 < x i ∧ x i < b * (l i : ℝ) + r / 2 at h₂
      rw [abs_lt]
      constructor
      · have hmul : b * (y i / b - 3) < b * (l i : ℝ) := by
          rw [mul_sub, mul_div_cancel₀ _ hb.ne']
          linarith only [h₁.1, h₂.2, har, he]
        have hl' := lt_of_mul_lt_mul_left hmul hb.le
        linarith only [hl']
      · apply (sub_lt_iff_lt_add).2
        have hmul : b * (l i : ℝ) < b * (3 + y i / b) := by
          rw [mul_add, mul_div_cancel₀ _ hb.ne']
          linarith only [h₁.2, h₂.1, har, he]
        exact lt_of_mul_lt_mul_left hmul hb.le
    refine Finset.mem_map.2 ⟨l - c, ?_, sub_add_cancel _ _⟩
    rw [localBlock_parentGrid, Finset.mem_Icc]
    constructor <;> intro i
    · have hfl : (c i : ℝ) ≤ y i / b := Int.floor_le _
      have h := (abs_lt.1 (hm i)).1
      change -(3 : ℤ) ≤ l i - c i
      exact_mod_cast (show -(3 : ℝ) ≤ (l i : ℝ) - (c i : ℝ) by linarith only [hfl, h])
    · have hfl : y i / b < (c i : ℝ) + 1 := Int.lt_floor_add_one _
      have h := (abs_lt.1 (hm i)).2
      have hlt : l i - c i < 4 := by
        exact_mod_cast (show (l i : ℝ) - (c i : ℝ) < 4 by linarith only [hfl, h])
      change l i - c i ≤ 3
      omega
  · rw [Finset.card_map, localBlock_card_parentGrid]

/-- At most (7^d) child supports can meet a single fine pairing cube.
The same bound works for the outer layer of assigned groups. -/
theorem localBlock_groupNeighbor_sum_le {d : ℕ} (m k : ℤ) (hk : 0 ≤ k)
    (Z : Finset (Fin d → ℤ)) (f : Vec d → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let b := (3 : ℝ) ^ (m + k - 1)
    let z (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
    let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
    let J := localBlock_groupNeighbors m k (Z.image z)
    ∑ l ∈ Z, ∑ i ∈ localBlock_fineNeighbors m k (z l), f (y i) ≤
      (7 : ℝ) ^ d * ∑ x ∈ J, f x := by
  classical
  intro b z y J
  let N (l : Fin d → ℤ) := (localBlock_fineNeighbors m k (z l)).image y
  have hy : Function.Injective y := by
    intro l l' h
    funext i
    have hh := congrFun h i
    change (3 : ℝ) ^ (m - 1) * (l i : ℝ) = (3 : ℝ) ^ (m - 1) * (l' i : ℝ) at hh
    exact_mod_cast mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)) hh
  have hsub (l : Fin d → ℤ) (hl : l ∈ Z) : N l ⊆ J := by
    intro x hx
    dsimp only [J, localBlock_groupNeighbors]
    rw [Finset.mem_biUnion]
    exact ⟨z l, Finset.mem_image_of_mem z hl, hx⟩
  have he (l : Fin d → ℤ) (hl : l ∈ Z) : N l = J.filter (fun x => x ∈ N l) := by
    ext x
    exact ⟨fun hx => Finset.mem_filter.2 ⟨hsub l hl hx, hx⟩,
      fun hx => (Finset.mem_filter.1 hx).2⟩
  calc
    _ = ∑ l ∈ Z, ∑ x ∈ N l, f x := by
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [N]
      rw [Finset.sum_image (fun _ _ _ _ h => hy h)]
    _ = ∑ x ∈ J, ∑ l ∈ Z, if x ∈ N l then f x else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.sum_filter, ← he l hl]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hf x)
      have hc : (Z.filter fun l => x ∈ N l).card ≤ 7 ^ d := by
        refine (Finset.card_le_card (t := Z.filter fun l =>
          (openCube x ((3 : ℝ) ^ m) ∩ openCube (z l) ((3 : ℝ) ^ (m + k))).Nonempty) ?_).trans
          (localBlock_card_childIncidence m k hk Z x)
        intro l hl
        obtain ⟨hl, hx⟩ := Finset.mem_filter.1 hl
        obtain ⟨i, hi, hEq⟩ := Finset.mem_image.1 hx
        have hh := (localBlock_mem_fineNeighbors m k (z l) i).1 hi
        exact Finset.mem_filter.2 ⟨hl, hEq ▸ hh⟩
      exact_mod_cast hc

/-- The number of distinct fine centers, times their volume relative to
the parent volume, is bounded by a dimensional constant. -/
theorem localBlock_groupNeighbor_volume_card_le {d : ℕ} (m k k1 : ℤ)
    (hk : 0 ≤ k) (_hk1 : 0 ≤ k1) (Z : Finset (Fin d → ℤ))
    (hZ : (Z.card : ℝ) ≤ ((3 : ℝ) ^ (k1 + 1)) ^ d) :
    let b := (3 : ℝ) ^ (m + k - 1)
    let z (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
    let J := localBlock_groupNeighbors m k (Z.image z)
    (volume (openCube (0 : Vec d) ((3 : ℝ) ^ m))).toReal /
      (volume (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + k1)))).toReal *
        (J.card : ℝ) ≤ (21 : ℝ) ^ d := by
  intro b z J
  classical
  let K := (localBlock_fineNeighbors m k (0 : Vec d)).card
  have hcard : J.card ≤ Z.card * K := by
    unfold J localBlock_groupNeighbors
    refine Finset.card_biUnion_le.trans ?_
    have hcard' (x : Vec d) (hx : x ∈ Z.image z) :
        (localBlock_fineNeighbors m k x).card = K := by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hx
      rw [show z l = (3 : ℝ) ^ (m + k - 1) • (fun i => (l i : ℝ)) from rfl,
        localBlock_childCenter_fineLattice m k hk l, ← zero_add
          ((3 : ℝ) ^ (m - 1) • fun i : Fin d => (((3 : ℤ) ^ k.toNat * l i : ℤ) : ℝ)),
        localBlock_fineNeighbors_translate, Finset.card_map]
    refine (Finset.sum_le_sum fun x hx => Finset.card_image_le.trans (hcard' x hx).le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ Finset.card_image_le
  have hK := localBlock_volume_card_fineNeighbors (d := d) m k hk
  let vr (j : ℤ) := (volume (openCube (0 : Vec d) ((3 : ℝ) ^ j))).toReal
  change vr m / vr (m + k + k1) * (J.card : ℝ) ≤ _
  change vr m / vr (m + k) * (K : ℝ) ≤ _ at hK
  have hv (j : ℤ) : vr j = ((3 : ℝ) ^ j) ^ d := by
    dsimp only [vr]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have he : vr (m + k + k1) = vr (m + k) * ((3 : ℝ) ^ k1) ^ d := by
    rw [hv, hv, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow]
  have hcard' : (J.card : ℝ) ≤ (Z.card : ℝ) * (K : ℝ) := by exact_mod_cast hcard
  have hz : (Z.card : ℝ) ≤ ((3 : ℝ) ^ k1) ^ d * (3 : ℝ) ^ d := by
    simpa only [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow] using hZ
  calc
    _ ≤ vr m / vr (m + k + k1) * ((Z.card : ℝ) * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hcard' (by rw [hv, hv]; positivity)
    _ ≤ vr m / vr (m + k + k1) * ((((3 : ℝ) ^ k1) ^ d * (3 : ℝ) ^ d) * (K : ℝ)) := by
      gcongr
    _ = (3 : ℝ) ^ d * (vr m / vr (m + k) * (K : ℝ)) := by
      rw [he]
      have hne : vr (m + k) ≠ 0 := by rw [hv]; positivity
      field_simp
    _ ≤ _ := by
      simpa only [← mul_pow, show (3 : ℝ) * 7 = 21 by norm_num] using
        mul_le_mul_of_nonneg_left hK (show 0 ≤ (3 : ℝ) ^ d by positivity)

end SpontaneousStochasticity.LocalBlock
