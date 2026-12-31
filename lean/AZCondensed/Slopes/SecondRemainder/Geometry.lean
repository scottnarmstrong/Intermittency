module

public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Slopes.Matrix.Scales
import Mathlib.Tactic.LinearCombination

/-! The third entry of the descending ladder and its relation to the indexed scales. -/

public section

open scoped ENNReal

namespace AZCondensed.Slopes

/-- The third scale of a consecutive triple is the endpoint or an earlier ladder scale. -/
theorem threeScaleLadder_third_mem (n g₀ h : ℤ) (J k i : ℕ) (hh : 0 < h)
    (hg₁ : g₀ ≤ n + h + 1) (hJ : 64 ≤ J) {c : ℤ}
    (hc : (threeScaleLadder n g₀ h J k)[i + 2]? = some c) :
    n + 2 ≤ c ∧ (c = n + 2 ∨ ∃ a : ℕ, a < k ∧ c = ladderScale g₀ h a) := by
  unfold threeScaleLadder at hc
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hc
  have hm := List.mem_of_getElem? hc
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨hm, hbound⟩ := List.mem_filter.1 hm
    simp only [decide_eq_true_eq] at hbound
    obtain ⟨b, _, hb⟩ := List.mem_map.1 hm
    have hJ' : (0 : ℤ) < J := by exact_mod_cast (show 0 < J by omega)
    have hJh : 0 ≤ (J : ℤ) * h := mul_nonneg hJ'.le hh.le
    have hstep : 1 ≤ ((b : ℤ) + 1) * (J : ℤ) := by
      exact one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    let a : ℤ := (k : ℤ) - 1 - ((b : ℤ) + 1) * J
    have he : c = g₀ + a * h := by
      rw [← hb, ladderScale]
      dsimp only [a]
      ring
    have ha : 0 ≤ a := by
      by_contra! hneg
      have hh' := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hh.le
      simp only [neg_one_mul] at hh'
      omega
    have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
    refine ⟨by omega, Or.inr ⟨a.toNat, ?_, ?_⟩⟩
    · have hlt : a < (k : ℤ) := by dsimp only [a]; omega
      exact_mod_cast (show (a.toNat : ℤ) < (k : ℤ) by rw [ha']; exact hlt)
    · rw [ladderScale, ha']; exact he
  · simp only [List.mem_singleton] at hm
    exact ⟨by omega, Or.inl hm⟩

theorem threeScaleLadder_moment_pos_finite {S : ℤ → ℝ≥0∞}
    {n g₀ h : ℤ} {J k i : ℕ} (hh : 0 < h) (hg₁ : g₀ ≤ n + h + 1)
    (hJ : 64 ≤ J) {c : ℤ} (hc : (threeScaleLadder n g₀ h J k)[i + 2]? = some c)
    (history : maximalHistory S n g₀ h (k - 1)) :
    n + 2 ≤ c ∧ 0 < S c ∧ S c < ⊤ := by
  obtain ⟨hc', h⟩ := threeScaleLadder_third_mem n g₀ h J k i hh hg₁ hJ hc
  refine ⟨hc', ?_⟩
  rcases h with rfl | ⟨a, ha, rfl⟩
  · have hb := history.2 0 0 le_rfl (Nat.zero_le _)
    exact ⟨lt_of_lt_of_le (by norm_num) history.1, ((le_max_left _ _).trans hb.1).trans_lt hb.2⟩
  · have hb := history.2 a a le_rfl (by omega)
    refine ⟨?_, (le_max_right _ _).trans_lt (hb.1.trans_lt hb.2)⟩
    by_contra! hzero
    have hz : S (ladderScale g₀ h a) = 0 := le_antisymm hzero bot_le
    rw [hz, mul_zero] at hb
    exact (not_le_of_gt (show (0 : ℝ≥0∞) < 1 / 2 by norm_num))
      (history.1.trans ((le_max_left _ _).trans hb.1))

private theorem ladder_filter_take {q k : ℕ} (hq : q ≤ k) :
    (List.range k).filter (fun a ↦ decide (a < q)) = List.range q := by
  conv_lhs => rw [show k = q + (k - q) by omega, List.range_add, List.filter_append]
  rw [List.filter_eq_self.2 (fun a ha ↦ decide_eq_true (List.mem_range.1 ha)),
    List.filter_eq_nil_iff.2, List.append_nil]
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  simp only [decide_eq_true_eq]
  omega

/-- The list and the indexed descending ladder enumerate the same scales. -/
theorem threeScaleLadder_eq_slopeScales {n g₀ h : ℤ} {J k : ℕ} (hh : 0 < h)
    (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + h + 1) (hJ : 64 ≤ J) (hk : 3 * J ≤ k) :
    threeScaleLadder n g₀ h J k = List.ofFn (slopeScale n g₀ h J k) := by
  let q := (k - 1) / J
  let r := (k - 1) % J
  have hJ0 : 0 < J := by omega
  have hk0 : 1 ≤ k := by omega
  have hq : 2 ≤ q := by
    exact (Nat.le_div_iff_mul_le hJ0).2 (by omega)
  have hr : r < J := Nat.mod_lt _ hJ0
  have hqr : (k : ℤ) - 1 = (q : ℤ) * J + (r : ℤ) := by
    have h := Nat.mod_add_div (k - 1) J
    change r + J * q = k - 1 at h
    have h' : (r : ℤ) + (J : ℤ) * q = ((k - 1 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_sub hk0, Nat.cast_one] at h'
    linarith only [h']
  let m := ladderScale g₀ h k
  let F (a : ℕ) := m - h - ((a : ℤ) + 1) * (J : ℤ) * h
  have hgood (a : ℕ) : (n + 2 + (J : ℤ) * h ≤ F a) ↔ a < q - 1 := by
    have he : F a = g₀ + (((q : ℤ) - (a : ℤ) - 1) * J + (r : ℤ)) * h := by
      dsimp only [F, m, ladderScale]
      linear_combination h * hqr
    have hJz : 0 ≤ (J : ℤ) := by positivity
    rw [he]
    constructor
    · intro hF
      by_contra! ha
      have ha' : (q : ℤ) - (a : ℤ) - 1 ≤ 0 := by omega
      have hB : ((q : ℤ) - (a : ℤ) - 1) * J + (r : ℤ) ≤ (J : ℤ) - 1 := by
        have hprod := mul_nonpos_of_nonpos_of_nonneg ha' hJz
        omega
      have hprod := mul_le_mul_of_nonneg_right hB hh.le
      linarith only [hprod, hg₁, hF]
    · intro ha
      have ha' : 1 ≤ (q : ℤ) - (a : ℤ) - 1 := by omega
      have hB : (J : ℤ) ≤ ((q : ℤ) - (a : ℤ) - 1) * J + (r : ℤ) := by
        have hprod := mul_le_mul_of_nonneg_right ha' hJz
        rw [one_mul] at hprod
        omega
      have hprod := mul_le_mul_of_nonneg_right hB hh.le
      linarith only [hprod, hg₀]
  have hfilter : ((List.range k).map F).filter (fun s ↦ decide (n + 2 + (J : ℤ) * h ≤ s))
      = (List.range (q - 1)).map F := by
    rw [List.filter_map]
    simp only [Function.comp_def, hgood]
    rw [ladder_filter_take ((Nat.sub_le _ _).trans
      ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)))]
  change [m, m - h] ++ ((List.range k).map F).filter _ ++ [n + 2] = _
  rw [hfilter]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_ofFn]
  rcases i with _ | _ | i
  · simp [slopeScale, m, ladderScale]
  · have hq' : q ≠ 0 := by omega
    simp [slopeScale, ← show q = (k - 1) / J from rfl, m, ladderScale, hq']
  · simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
    by_cases hi : i < q - 1
    · have hᵢ : i + 2 < q + 2 := by omega
      have hn : i + 2 ≠ q + 1 := by omega
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
        List.getElem?_range hi, dite_eq_left hᵢ]
      simp only [Option.map_some, F, slopeScale, m, ladderScale, Nat.succ_ne_zero, ite_false,
        ← show q = (k - 1) / J from rfl, hn, Nat.cast_add]
      congr 1
      ring
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi), List.length_map,
        List.length_range]
      by_cases he : i = q - 1
      · have hᵢ : i + 2 < q + 2 := by omega
        have hn : i + 2 = q + 1 := by omega
        rw [show i - (q - 1) = 0 by omega, dite_eq_left hᵢ]
        change some (n + 2) = some (slopeScale n g₀ h J k ⟨i + 2, hᵢ⟩)
        unfold slopeScale
        rw [ite_eq_right (show i + 2 ≠ 0 by omega), ite_eq_left hn]
      · have hᵢ : ¬ i + 2 < q + 2 := by omega
        rw [dite_eq_right hᵢ, List.getElem?_eq_none (by simp; omega)]

end AZCondensed.Slopes
