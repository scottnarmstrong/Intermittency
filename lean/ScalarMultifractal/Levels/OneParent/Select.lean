module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-!
# Selection of the children

Source: `sections/07-levels.tex:129-133` (proof of Proposition 7.5, Step 6). The cells of one scale are
indexed by `ℤ^d` and `a z ≥ 0` is the mass of the cell `z` divided by the mass of the parent. Bounds of the
sums of `a^{b-ε}`, `a^{b+ε}` and `a^b` leave many cells with a mass near `3^{-tL}` in a large neighbourhood.
From each of them a walk which doubles the mass at each step ends at a cell with
`∑_{|w| ≤ 40} a (z + w) ≤ 2 · 81^d a z`, and a residue class of the end cells modulo `82` is separated.
-/

public section

open Finset

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The indices `w` with `|w|_∞ ≤ N`. -/
@[expose] def offsets (d N : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Icc (-(N : ℤ)) N

theorem mem_offsets {N : ℕ} {w : Fin d → ℤ} : w ∈ offsets d N ↔ ∀ i, |w i| ≤ N := by
  simp [offsets, abs_le]

theorem card_offsets (d N : ℕ) : (offsets d N).card = (2 * N + 1) ^ d := by
  rw [offsets, Fintype.card_piFinset]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

private theorem add_mem_offsets {N N' : ℕ} {w w' : Fin d → ℤ} (h : w ∈ offsets d N) (h' : w' ∈ offsets d N') :
    w + w' ∈ offsets d (N + N') := by
  rw [mem_offsets] at *
  intro i
  push_cast
  exact (abs_add_le _ _).trans (add_le_add (h i) (h' i))

private theorem offsets_mono {N N' : ℕ} (h : N ≤ N') : offsets d N ⊆ offsets d N' := fun w hw ↦ by
  rw [mem_offsets] at *
  exact fun i ↦ (hw i).trans (by exact_mod_cast h)

/-- **The walk to a doubling cell.** If `a z₀ ≥ α`, `a ≤ β` within the distance `N` of `z₀`,
`β < 2^J α` and `40 J ≤ N`, there is a cell `z` within the distance `N` with `α ≤ a z ≤ β` and
`∑_{|w| ≤ 40} a (z + w) ≤ 2 · 81^d a z`. -/
theorem exists_doubling_end {a : (Fin d → ℤ) → ℝ} {α β : ℝ} {N J : ℕ} {z₀ : Fin d → ℤ}
    (h₀ : α ≤ a z₀) (hβ : ∀ w ∈ offsets d N, a (z₀ + w) ≤ β) (hJ : β < 2 ^ J * α) (hJN : 40 * J ≤ N) :
    ∃ w ∈ offsets d N, α ≤ a (z₀ + w) ∧
      ∑ w' ∈ offsets d 40, a (z₀ + w + w') ≤ 2 * 81 ^ d * a (z₀ + w) := by
  by_contra! h
  have key : ∀ j ≤ J, ∃ w ∈ offsets d (40 * j), 2 ^ j * α ≤ a (z₀ + w) ∧ α ≤ a (z₀ + w) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨0, by simp [mem_offsets], by simpa using h₀, by simpa using h₀⟩
    | succ j ih =>
      intro hj
      obtain ⟨w, hw, h1, h2⟩ := ih (by omega)
      have h3 := h w (offsets_mono (by omega) hw) h2
      obtain ⟨w', hw', h4⟩ : ∃ w' ∈ offsets d 40, 2 * a (z₀ + w) < a (z₀ + w + w') := by
        by_contra! h4
        have h5 := sum_le_card_nsmul _ _ _ h4
        rw [card_offsets, nsmul_eq_mul] at h5
        push_cast at h5
        linarith
      have h5 : α ≤ a (z₀ + w + w') ∨ a (z₀ + w) < 0 := by
        by_cases h6 : 0 ≤ a (z₀ + w)
        · exact .inl (by linarith)
        · exact .inr (not_le.1 h6)
      by_cases h6 : 0 ≤ a (z₀ + w)
      · refine ⟨w + w', by simpa [mul_add] using add_mem_offsets hw hw', ?_, ?_⟩
        · rw [← add_assoc, pow_succ]
          linarith
        · rw [← add_assoc]
          linarith
      · -- a negative mass contradicts `β < 2^J α`
        exfalso
        have h7 := hβ 0 (by simp [mem_offsets])
        rw [add_zero] at h7
        have hα : α < 0 := h2.trans_lt (not_le.1 h6)
        have h8 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
        nlinarith
  obtain ⟨w, hw, h1, -⟩ := key J le_rfl
  exact (hJ.trans_le h1).not_ge (hβ w (offsets_mono hJN hw))

/-- Some residue class modulo `82` contains a proportion `82^{-d}` of a finite set of indices. -/
private theorem exists_residue_class (E : Finset (Fin d → ℤ)) :
    ∃ 𝒬 ⊆ E, E.card ≤ 82 ^ d * 𝒬.card ∧
      ∀ z ∈ 𝒬, ∀ z' ∈ 𝒬, z ≠ z' → ∃ i, 82 ≤ |z i - z' i| := by
  classical
  let r (z : Fin d → ℤ) (i : Fin d) : ZMod 82 := (z i : ZMod 82)
  obtain ⟨y, -, hy⟩ := exists_max_image (univ : Finset (Fin d → ZMod 82))
    (fun y ↦ (E.filter fun z ↦ r z = y).card) univ_nonempty
  refine ⟨E.filter fun z ↦ r z = y, filter_subset _ _, ?_, fun z hz z' hz' hne ↦ ?_⟩
  · rw [card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ ↦ mem_coe.2 (mem_univ _)]
    refine (sum_le_card_nsmul _ _ _ hy).trans_eq ?_
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have h1 : r z i = r z' i := congrFun ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm) i
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 82).1 h1
    refine ⟨i, ?_⟩
    rw [abs_sub_comm]
    exact Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 (Ne.symm hi))) ((dvd_abs _ _).2 h2)

/-- The terms with a mass below `α`. -/
private theorem sum_small_le {a : (Fin d → ℤ) → ℝ} (ha : ∀ z, 0 ≤ a z) {b ε α : ℝ} (hε : 0 < ε)
    (hb : 0 < b - ε) (hα : 0 < α) {S S' : Finset (Fin d → ℤ)} (hS : S ⊆ S')
    [DecidablePred fun z ↦ a z < α] :
    ∑ z ∈ S.filter fun z ↦ a z < α, a z ^ b ≤ α ^ ε * ∑ z ∈ S', a z ^ (b - ε) := by
  rw [mul_sum]
  refine (sum_le_sum fun z hz ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hS)
    fun z _ _ ↦ mul_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg (ha z) _))
  have h := (mem_filter.1 hz).2
  rw [show b = ε + (b - ε) by ring, Real.rpow_add_of_nonneg (ha z) hε.le hb.le, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ha z) h.le hε.le) (Real.rpow_nonneg (ha z) _)

/-- The terms with a mass above `β` in their neighbourhood. -/
private theorem sum_large_le {a : (Fin d → ℤ) → ℝ} (ha : ∀ z, 0 ≤ a z) {b ε β : ℝ} (hε : 0 < ε)
    (hb : 0 < b - ε) (hβ : 0 < β) {N : ℕ} {S S' : Finset (Fin d → ℤ)}
    (hS : ∀ z ∈ S, ∀ w ∈ offsets d N, z + w ∈ S')
    [DecidablePred fun z ↦ ∃ w ∈ offsets d N, β < a (z + w)] :
    ∑ z ∈ S.filter fun z ↦ ∃ w ∈ offsets d N, β < a (z + w), a z ^ b ≤
      β ^ (-ε) * ((2 * N + 1) ^ d * ∑ z ∈ S', a z ^ (b + ε)) := by
  have hb0 : 0 < b := by linarith
  have h0 (z) : 0 ≤ a z ^ (b + ε) := Real.rpow_nonneg (ha z) _
  have h1 (z) (hz : z ∈ S.filter fun z ↦ ∃ w ∈ offsets d N, β < a (z + w)) :
      a z ^ b ≤ β ^ (-ε) * ∑ w ∈ offsets d N, a (z + w) ^ (b + ε) := by
    obtain ⟨w, hw, hw'⟩ := (mem_filter.1 hz).2
    have h2 : ∃ v ∈ offsets d N, β < a (z + v) ∧ a z ≤ a (z + v) := by
      by_cases h : a z ≤ a (z + w)
      · exact ⟨w, hw, hw', h⟩
      · refine ⟨0, by simp [mem_offsets], ?_, by simp⟩
        rw [add_zero]
        exact hw'.trans (not_le.1 h)
    obtain ⟨v, hv, h3, h4⟩ := h2
    calc a z ^ b ≤ a (z + v) ^ b := Real.rpow_le_rpow (ha z) h4 hb0.le
      _ = a (z + v) ^ (-ε) * a (z + v) ^ (b + ε) := by
        rw [← Real.rpow_add (hβ.trans h3)]
        congr 1
        ring
      _ ≤ β ^ (-ε) * a (z + v) ^ (b + ε) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hβ h3.le (by linarith)) (h0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun w ↦ a (z + w) ^ (b + ε)) (fun w _ ↦ h0 _) hv) (Real.rpow_nonneg hβ.le _)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hβ.le _)
  refine (sum_le_card_nsmul _ _ _ fun w hw ↦ ?_).trans_eq (b := (offsets d N).card • ∑ z ∈ S', a z ^ (b + ε)) ?_
  · refine (sum_map _ (addRightEmbedding w) fun z ↦ a z ^ (b + ε)).symm.trans_le ?_
    refine sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun z _ _ ↦ h0 z
    obtain ⟨z', hz', rfl⟩ := mem_map.1 hz
    exact hS z' (mem_filter.1 hz').1 w hw
  · rw [card_offsets, nsmul_eq_mul]
    push_cast
    rfl

/-- **Selection of the children.** Let `A₋`, `A₊` bound the sums of `a^{b-ε}` and `a^{b+ε}` over a
neighbourhood `S'` of `S`, and let `B` be a lower bound of the sum of `a^b` over `S`. If the terms with
`a < α`, and those with `a > β` in their neighbourhood, contribute at most `B/4` each, there are at least
`(B/2) β^{-b} (2N+1)^{-d} 82^{-d}` cells near `S` with `α ≤ a ≤ β` and
`∑_{|w| ≤ 40} a (z + w) ≤ 2 · 81^d a z`, whose indices differ by at least `82` in some coordinate. -/
theorem exists_children_indices {a : (Fin d → ℤ) → ℝ} (ha : ∀ z, 0 ≤ a z) {b ε α β A₁ A₂ B : ℝ}
    (hε : 0 < ε) (hb : 0 < b - ε) (hα : 0 < α) (hβ : 0 < β) {N J : ℕ} {S S' : Finset (Fin d → ℤ)}
    (hS : ∀ z ∈ S, ∀ w ∈ offsets d N, z + w ∈ S') (h₁ : ∑ z ∈ S', a z ^ (b - ε) ≤ A₁)
    (h₂ : ∑ z ∈ S', a z ^ (b + ε) ≤ A₂) (h₃ : B ≤ ∑ z ∈ S, a z ^ b) (h₄ : α ^ ε * A₁ ≤ B / 4)
    (h₅ : β ^ (-ε) * ((2 * N + 1) ^ d * A₂) ≤ B / 4) (hJ : β < 2 ^ J * α) (hJN : 40 * J ≤ N) :
    ∃ 𝒬 : Finset (Fin d → ℤ), B / 2 * β ^ (-b) ≤ (2 * N + 1) ^ d * 82 ^ d * 𝒬.card ∧
      (∀ z ∈ 𝒬, (∃ z₀ ∈ S, ∃ w ∈ offsets d N, z = z₀ + w) ∧ α ≤ a z ∧ a z ≤ β ∧
        ∑ w ∈ offsets d 40, a (z + w) ≤ 2 * 81 ^ d * a z) ∧
      ∀ z ∈ 𝒬, ∀ z' ∈ 𝒬, z ≠ z' → ∃ i, 82 ≤ |z i - z' i| := by
  classical
  have hb0 : 0 < b := by linarith
  have h0 : (0 : Fin d → ℤ) ∈ offsets d N := by simp [mem_offsets]
  let A := S.filter fun z ↦ α ≤ a z ∧ ∀ w ∈ offsets d N, a (z + w) ≤ β
  have hsplit : ∑ z ∈ S, a z ^ b ≤ ∑ z ∈ A, a z ^ b + ∑ z ∈ S.filter fun z ↦ a z < α, a z ^ b +
      ∑ z ∈ S.filter fun z ↦ ∃ w ∈ offsets d N, β < a (z + w), a z ^ b := by
    simp only [A, sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z _ ↦ ?_
    have hz : 0 ≤ a z ^ b := Real.rpow_nonneg (ha z) _
    by_cases h1 : a z < α
    · rw [ite_eq_left h1]
      split_ifs <;> linarith
    · by_cases h2 : ∃ w ∈ offsets d N, β < a (z + w)
      · rw [ite_eq_left h2]
        split_ifs <;> linarith
      · have h3 : α ≤ a z ∧ ∀ w ∈ offsets d N, a (z + w) ≤ β := ⟨not_lt.1 h1, by simpa using h2⟩
        rw [ite_eq_left h3]
        split_ifs
        linarith
  have hs1 := (sum_small_le ha hε hb hα (S := S) (S' := S') fun z hz ↦ by simpa using hS z hz 0 h0).trans
    ((mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hα.le _)).trans h₄)
  have hs2 := (sum_large_le ha hε hb hβ hS).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (by positivity)) (Real.rpow_nonneg hβ.le _)).trans h₅)
  have hA : B / 2 ≤ A.card * β ^ b := by
    have h1 : ∑ z ∈ A, a z ^ b ≤ A.card * β ^ b := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun z hz ↦ Real.rpow_le_rpow (ha z) ?_ hb0.le
      simpa using (mem_filter.1 hz).2.2 0 h0
    linarith
  have hA' : B / 2 * β ^ (-b) ≤ A.card := by
    rw [Real.rpow_neg hβ.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hβ _)]
    exact hA
  -- the end cells of the walks
  have hend (z) (hz : z ∈ A) := exists_doubling_end (mem_filter.1 hz).2.1 (mem_filter.1 hz).2.2 hJ hJN
  choose! w hw hw₁ hw₂ using hend
  let E := A.image fun z ↦ z + w z
  have hAE : A.card ≤ (2 * N + 1) ^ d * E.card := by
    refine card_le_mul_card_image A _ fun y _ ↦ ?_
    rw [← card_offsets]
    refine card_le_card_of_injOn (fun z ↦ y - z) (fun z hz ↦ ?_) (sub_right_injective.injOn)
    obtain ⟨hz', rfl⟩ := mem_filter.1 (mem_coe.1 hz)
    simpa using hw z hz'
  obtain ⟨𝒬, h𝒬, hc, hsep⟩ := exists_residue_class E
  refine ⟨𝒬, hA'.trans ?_, fun y hy ↦ ?_, hsep⟩
  · have h1 : A.card ≤ (2 * N + 1) ^ d * (82 ^ d * 𝒬.card) := hAE.trans (Nat.mul_le_mul_left _ hc)
    rw [mul_assoc]
    exact_mod_cast h1
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 (h𝒬 hy)
    exact ⟨⟨z, (mem_filter.1 hz).1, w z, hw z hz, rfl⟩, hw₁ z hz, (mem_filter.1 hz).2.2 _ (hw z hz), hw₂ z hz⟩

end ScalarMultifractal.Levels.OneParent
