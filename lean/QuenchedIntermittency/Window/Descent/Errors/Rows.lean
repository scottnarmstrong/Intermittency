module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Row weights for the descent (`04-window.tex`, proof of Lemma 6.2 (a))

The errors of the scales `r ∈ [a, b - 1]` of a descent are sums with the geometric weights
`3^{-s (r - ι)}` and `3^{-s |r - k|}`, `s = 2^{-8}`. Summing over `r` gives the weight
`w_ι = 3^{-s dist(ι, [a, b])}` of the column `ι`, whose total is at most `b - a + 1 + 2 G`,
`G = (1 - 3^{-s})⁻¹`. -/

public section

open Finset

namespace QuenchedIntermittency.Window

/-- `G = (1 - 3^{-1/256})⁻¹`, the sum of the geometric series of ratio `3^{-1/256}`. -/
noncomputable def qidesA_geom : ℝ := (1 - (3 : ℝ) ^ (-(1 / 256) : ℝ))⁻¹

/-- The weight `3^{-dist(k, [a, b]) / 256}` of the column `k`. -/
noncomputable def qidesA_weight (a b k : ℤ) : ℝ :=
  (3 : ℝ) ^ (-(1 / 256 : ℝ) * ((max 0 (a - k) + max 0 (k - b) : ℤ) : ℝ))

private theorem qidesA_ratio_lt_one : (3 : ℝ) ^ (-(1 / 256) : ℝ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- `G` is positive. -/
theorem qidesA_geom_pos : 0 < qidesA_geom := inv_pos.2 (sub_pos.2 qidesA_ratio_lt_one)

/-- The weights are positive. -/
theorem qidesA_weight_pos (a b k : ℤ) : 0 < qidesA_weight a b k := Real.rpow_pos_of_pos three_pos _

/-- The weights are at most one. -/
theorem qidesA_weight_le_one (a b k : ℤ) : qidesA_weight a b k ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) ?_)
  exact_mod_cast add_nonneg (le_max_left (0 : ℤ) _) (le_max_left (0 : ℤ) _)

/-- `3^{-n / 256} = (3^{-1/256})^n` for a nonnegative integer `n`. -/
private theorem qidesA_rpow_eq {n : ℤ} (hn : 0 ≤ n) :
    (3 : ℝ) ^ (-(1 / 256 : ℝ) * (n : ℝ)) = ((3 : ℝ) ^ (-(1 / 256) : ℝ)) ^ n.toNat := by
  rw [← Real.rpow_mul_natCast three_pos.le]
  congr 2
  exact_mod_cast (Int.toNat_of_nonneg hn).symm

private theorem qidesA_sum_pow_le (s : Finset ℤ) (n : ℤ → ℤ) (hn : ∀ k ∈ s, 0 ≤ n k)
    (hinj : Set.InjOn n s) :
    ∑ k ∈ s, (3 : ℝ) ^ (-(1 / 256 : ℝ) * (n k : ℝ)) ≤ qidesA_geom := by
  set ρ : ℝ := (3 : ℝ) ^ (-(1 / 256) : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos three_pos _).le
  have hinj' : Set.InjOn (fun k ↦ (n k).toNat) s := fun x hx y hy h ↦ by
    refine hinj hx hy ?_
    have h' : (n x).toNat = (n y).toNat := h
    have := hn x hx
    have := hn y hy
    omega
  rw [sum_congr rfl fun k hk ↦ qidesA_rpow_eq (hn k hk), ← sum_image (f := fun m ↦ ρ ^ m) hinj']
  exact (summable_geometric_of_lt_one hρ0 qidesA_ratio_lt_one).sum_le_tsum _
    (fun _ _ ↦ pow_nonneg hρ0 _) |>.trans_eq (tsum_geometric_of_lt_one hρ0 qidesA_ratio_lt_one)

/-- The total weight of finitely many columns is at most `b - a + 1 + 2 G`. -/
theorem qidesA_sum_weight_le {a b : ℤ} (hab : a ≤ b) (s : Finset ℤ) :
    ∑ k ∈ s, qidesA_weight a b k ≤ (b : ℝ) - a + 1 + 2 * qidesA_geom := by
  have hlo : ∑ k ∈ s with k < a, qidesA_weight a b k ≤ qidesA_geom := by
    refine le_of_eq_of_le (sum_congr rfl fun k hk ↦ ?_)
      (qidesA_sum_pow_le _ (fun k ↦ a - k) (fun k hk ↦ by have := (mem_filter.1 hk).2; omega)
        fun x _ y _ h ↦ by simpa using h)
    have := (mem_filter.1 hk).2
    rw [qidesA_weight, max_eq_right (by omega), max_eq_left (by omega), add_zero]
  have hhi : ∑ k ∈ s with ¬k < a ∧ b < k, qidesA_weight a b k ≤ qidesA_geom := by
    refine le_of_eq_of_le (sum_congr rfl fun k hk ↦ ?_)
      (qidesA_sum_pow_le _ (fun k ↦ k - b) (fun k hk ↦ by have := (mem_filter.1 hk).2; omega)
        fun x _ y _ h ↦ by simpa using h)
    have := (mem_filter.1 hk).2
    rw [qidesA_weight, max_eq_left (by omega), max_eq_right (by omega), zero_add]
  have hmid : ∑ k ∈ s with ¬k < a ∧ ¬b < k, qidesA_weight a b k ≤ (b : ℝ) - a + 1 := by
    refine (sum_le_card_nsmul _ _ 1 fun k _ ↦ qidesA_weight_le_one a b k).trans ?_
    have hcard : (s.filter fun k ↦ ¬k < a ∧ ¬b < k).card ≤ (Icc a b).card :=
      card_le_card fun k hk ↦ by
        have := (mem_filter.1 hk).2
        exact mem_Icc.2 (by omega)
    rw [Int.card_Icc] at hcard
    rw [nsmul_eq_mul, mul_one]
    have h : ((s.filter fun k ↦ ¬k < a ∧ ¬b < k).card : ℤ) ≤ b - a + 1 := by omega
    exact_mod_cast h
  rw [← sum_filter_add_sum_filter_not s (· < a),
    ← sum_filter_add_sum_filter_not (s.filter fun k ↦ ¬k < a) (b < ·), filter_filter,
    filter_filter]
  linarith only [hlo, hhi, hmid]

/-- The row sum of a past-weighted column: `∑_{r ∈ [a, b-1], k ≤ r} 3^{-(r-k)/256} ≤ G w_k`. -/
theorem qidesA_sum_past_le (a b k : ℤ) :
    ∑ r ∈ Icc a (b - 1) with k ≤ r, (3 : ℝ) ^ (-(1 / 256 : ℝ) * ((r : ℝ) - k)) ≤
      qidesA_geom * qidesA_weight a b k := by
  by_cases hk : b < k
  · rw [filter_false_of_mem fun r hr ↦ by have := (mem_Icc.1 hr).2; omega, sum_empty]
    exact mul_nonneg qidesA_geom_pos.le (qidesA_weight_pos a b k).le
  have hterm : ∀ r : ℤ, (3 : ℝ) ^ (-(1 / 256 : ℝ) * ((r : ℝ) - k)) =
      (3 : ℝ) ^ (-(1 / 256 : ℝ) * ((r - max k a : ℤ) : ℝ)) * qidesA_weight a b k := fun r ↦ by
    rw [qidesA_weight, ← Real.rpow_add three_pos, ← mul_add, ← Int.cast_add, ← Int.cast_sub]
    congr 3
    omega
  rw [sum_congr rfl fun r _ ↦ hterm r, ← sum_mul]
  refine mul_le_mul_of_nonneg_right (qidesA_sum_pow_le _ (fun r ↦ r - max k a) (fun r hr ↦ ?_)
    fun x _ y _ h ↦ by simpa using h) (qidesA_weight_pos a b k).le
  obtain ⟨hr, h⟩ := mem_filter.1 hr
  have := (mem_Icc.1 hr).1
  omega

/-- The row sum of a two-sided column: `∑_{r ∈ [a, b-1]} 3^{-|r-k|/256} ≤ 2 G w_k`. -/
theorem qidesA_sum_abs_le {a b : ℤ} (hab : a ≤ b) (k : ℤ) :
    ∑ r ∈ Icc a (b - 1), (3 : ℝ) ^ (-(1 / 256 : ℝ) * |(r : ℝ) - k|) ≤
      2 * qidesA_geom * qidesA_weight a b k := by
  set c : ℤ := max a (min k b) with hc
  have hterm : ∀ r ∈ Icc a (b - 1), (3 : ℝ) ^ (-(1 / 256 : ℝ) * |(r : ℝ) - k|) =
      (3 : ℝ) ^ (-(1 / 256 : ℝ) * ((|r - c| : ℤ) : ℝ)) * qidesA_weight a b k := fun r hr ↦ by
    have h := mem_Icc.1 hr
    rw [qidesA_weight, ← Real.rpow_add three_pos, ← mul_add, ← Int.cast_add, ← Int.cast_sub,
      ← Int.cast_abs]
    congr 3
    rw [hc]
    rcases le_total k a with hka | hka
    · rw [min_eq_left (hka.trans hab), max_eq_left hka, max_eq_right (by omega : 0 ≤ a - k),
        max_eq_left (by omega : k - b ≤ 0), abs_of_nonneg (by omega : 0 ≤ r - k),
        abs_of_nonneg (by omega : 0 ≤ r - a)]
      omega
    rcases le_total k b with hkb | hkb
    · rw [min_eq_left hkb, max_eq_right hka, max_eq_left (by omega : a - k ≤ 0),
        max_eq_left (by omega : k - b ≤ 0), add_zero, add_zero]
    · rw [min_eq_right hkb, max_eq_right hab, max_eq_left (by omega : a - k ≤ 0),
        max_eq_right (by omega : 0 ≤ k - b), abs_of_nonpos (by omega : r - k ≤ 0),
        abs_of_nonpos (by omega : r - b ≤ 0)]
      omega
  rw [sum_congr rfl hterm, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (qidesA_weight_pos a b k).le
  have hup : ∑ r ∈ Icc a (b - 1) with c ≤ r, (3 : ℝ) ^ (-(1 / 256 : ℝ) * ((|r - c| : ℤ) : ℝ)) ≤
      qidesA_geom := by
    refine qidesA_sum_pow_le _ (fun r ↦ |r - c|) (fun _ _ ↦ abs_nonneg _) fun x hx y hy h ↦ ?_
    have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    simp only [abs_of_nonneg (sub_nonneg.2 hx'), abs_of_nonneg (sub_nonneg.2 hy')] at h
    omega
  have hdown : ∑ r ∈ Icc a (b - 1) with ¬c ≤ r,
      (3 : ℝ) ^ (-(1 / 256 : ℝ) * ((|r - c| : ℤ) : ℝ)) ≤ qidesA_geom := by
    refine qidesA_sum_pow_le _ (fun r ↦ |r - c|) (fun _ _ ↦ abs_nonneg _) fun x hx y hy h ↦ ?_
    have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    simp only [abs_of_neg (show x - c < 0 by omega), abs_of_neg (show y - c < 0 by omega)] at h
    omega
  rw [← sum_filter_add_sum_filter_not _ (c ≤ ·)]
  linarith only [hup, hdown]

end QuenchedIntermittency.Window
