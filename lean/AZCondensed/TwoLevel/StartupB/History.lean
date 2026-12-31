module

public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.threeScaleLadder
import Mathlib.Tactic.Linarith

/-! # History on the scales of the descending comparison -/

public section

open scoped ENNReal

namespace AZCondensed.TwoLevel

private theorem startup_third_scale_index {n g₀ h : ℤ} {J k : ℕ}
    (hh : 1 ≤ h) (hg₁ : g₀ ≤ n + h + 1) (hkJ : J + 1 ≤ k)
    {c : ℤ} (hc : c ∈ (threeScaleLadder n g₀ h J k).drop 2) :
    c = n + 2 ∨ ∃ a : ℕ, a ≤ k - (J + 1) ∧ c = ladderScale g₀ h a := by
  let b := k - (J + 1)
  change c = n + 2 ∨ ∃ a : ℕ, a ≤ b ∧ c = ladderScale g₀ h a
  simp only [threeScaleLadder, List.cons_append, List.nil_append, List.drop_succ_cons,
    List.drop_zero, List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | hc
  · right
    have hcfilter := List.mem_filter.mp hc
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hcfilter.1
    have hcge : n + 2 + (J : ℤ) * h ≤ c := of_decide_eq_true hcfilter.2
    let t : ℤ := (k : ℤ) - 1 - ((i : ℤ) + 1) * (J : ℤ)
    have hce : c = g₀ + t * h := by
      rw [← hi]
      dsimp [t, ladderScale]
      ring
    have ht0 : 0 ≤ t := by
      by_contra! hneg
      have hmul := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) (show 0 ≤ h by omega)
      rw [hce] at hcge
      have hjh : 0 ≤ (J : ℤ) * h := by positivity
      linarith only [hmul, hcge, hg₁, hjh]
    have htb : t ≤ (b : ℤ) := by
      dsimp [t, b]
      rw [Nat.cast_sub hkJ, Nat.cast_add, Nat.cast_one]
      have hmul : (J : ℤ) ≤ ((i : ℤ) + 1) * (J : ℤ) := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (i : ℤ) + 1 by omega)
          (show (0 : ℤ) ≤ J by positivity)
        simpa only [one_mul] using this
      linarith only [hmul]
    refine ⟨t.toNat, ?_, ?_⟩
    · exact_mod_cast (show (t.toNat : ℤ) ≤ (b : ℤ) by rwa [Int.toNat_of_nonneg ht0])
    · rw [hce, ladderScale, Int.toNat_of_nonneg ht0]
  · exact Or.inl hc

/-- Equation (8.3). The history through k−1 compares each third scale in the descending ladder with
the base moment and the third scale of the first triple. -/
theorem threeScale_history {S : ℤ → ℝ≥0∞} {n g₀ h : ℤ} {J k : ℕ}
    (hh : 1 ≤ h) (_hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + h + 1)
    (hJ : 64 ≤ J) (hk : 3 * J ≤ k)
    (history : maximalHistory S n g₀ h (k - 1))
    {c : ℤ} (hc : c ∈ (threeScaleLadder n g₀ h J k).drop 2) :
    let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
    1 / 4 ≤ S (n + 2) / 2 ∧ S (n + 2) / 2 ≤ S c ∧ S c ≤ 2 * S L' := by
  have hkJ : J + 1 ≤ k := by omega
  let b := k - (J + 1)
  have hb : b ≤ k - 1 := by omega
  have hL : ladderScale g₀ h k - ((J : ℤ) + 1) * h = ladderScale g₀ h b := by
    simp only [ladderScale, b, Nat.cast_sub hkJ, Nat.cast_add, Nat.cast_one]
    ring
  dsimp only
  rw [hL]
  have hbase := history.1
  have hbound := history.2 0 b (Nat.zero_le _) hb
  have hquarter : (1 / 4 : ℝ≥0∞) ≤ S (n + 2) / 2 := by
    calc
      _ = (1 / 2 : ℝ≥0∞) / 2 := by
        simp only [div_eq_mul_inv, one_mul]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)),
          show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
      _ ≤ _ := ENNReal.div_le_div_right hbase 2
  have hc' := startup_third_scale_index hh hg₁ hkJ hc
  refine ⟨hquarter, ?_, ?_⟩
  · rcases hc' with rfl | ⟨a, ha, rfl⟩
    · calc
        _ ≤ S (n + 2) / 1 := ENNReal.div_le_div_left (by norm_num) _
        _ = _ := by simp
    · rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      simpa only [mul_comm] using (le_max_left _ _).trans (history.2 a a le_rfl (ha.trans hb)).1
  · rcases hc' with rfl | ⟨a, ha, rfl⟩
    · exact (le_max_left _ _).trans hbound.1
    · exact (le_max_right _ _).trans (history.2 a b ha hb).1

/-- Each third scale has the history required by the weighted spatial estimate,
using the ladder restarted at the endpoint for the last triple. -/
theorem maximalHistory_at_third_scale {S : ℤ → ℝ≥0∞} {n g₀ h : ℤ} {J k : ℕ}
    (hh : 1 ≤ h) (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + h + 1)
    (hJ : 64 ≤ J) (hk : 3 * J ≤ k)
    (history : maximalHistory S n g₀ h (k - 1))
    {c : ℤ} (hc : c ∈ (threeScaleLadder n g₀ h J k).drop 2) :
    ∃ b₀ : ℤ, ∃ b : ℕ, n + 2 ≤ b₀ ∧ b₀ ≤ n + h + 1 ∧ c = ladderScale b₀ h b ∧
      maximalHistory S n b₀ h b := by
  rcases startup_third_scale_index hh hg₁ (show J + 1 ≤ k by omega) hc with rfl | ⟨b, hb, rfl⟩
  · have hs : S (n + 2) < ⊤ := ((le_max_left _ _).trans (history.2 0 0 le_rfl (Nat.zero_le _)).1).trans_lt
      (history.2 0 0 le_rfl (Nat.zero_le _)).2
    refine ⟨n + 2, 0, le_rfl, by omega, by simp [ladderScale], history.1, ?_⟩
    intro a b hab hb
    have hb' : b = 0 := by omega
    have ha' : a = 0 := by omega
    subst a
    subst b
    simpa only [ladderScale, Nat.cast_zero, zero_mul, add_zero, max_self] using
      And.intro (le_mul_of_one_le_left' (a := S (n + 2)) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        (ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) hs)
  · exact ⟨g₀, b, hg₀, hg₁, rfl, history.1, fun a j haj hj ↦
      history.2 a j haj (show j ≤ k - 1 by omega)⟩

end AZCondensed.TwoLevel
