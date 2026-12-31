module

public import SpontaneousStochasticity.Omit.LoadScale

/-! # Absorbing the cover loss in the forcing bound -/

public section

namespace SpontaneousStochasticity.Omit

open Interfaces.Omit

/-- The factor left by the order-24 maximum and the upper-shell
derivatives is at most `ε` after the deterministic width gap. The
constant accounts for the fixed padding of the finite cover. -/
theorem omission_load_cover_decay (d : ℕ) (Chom : ℝ) {eps gamma : ℝ}
    (heps : eps ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hg : 0 < gamma) (hg₁ : gamma ≤ 1) (m : ℤ)
    (hn : m ≤ m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉) :
    let n₂ := m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉
    let h₀ := omissionLowerWidth d Chom eps gamma
    ((3 : ℝ) ^ (n₂ + 2 - m - h₀)) *
      ((3 : ℝ) ^ (d * (n₂ - m + 3).toNat)) ^ (1 / 24 : ℝ) ≤
        (3 : ℝ) ^ ((d : ℝ) / 8) * eps := by
  intro n₂ h₀
  have hn' : 0 ≤ n₂ - m := sub_nonneg.mpr hn
  have hcount : ((3 : ℝ) ^ (d * (n₂ - m + 3).toNat)) ^ (1 / 24 : ℝ) =
      (3 : ℝ) ^ ((d : ℝ) / 8) * (3 : ℝ) ^ ((d : ℝ) * (n₂ - m : ℤ) / 24) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    push_cast
    rw [show (↑(n₂ - m + 3).toNat : ℝ) = ((n₂ - m + 3 : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n₂ - m + 3 by omega)]
    push_cast
    ring
  have hlog : 0 ≤ ⌈Real.log gamma⁻¹ / Real.log 3⌉ := by
    have hh : 0 ≤ Real.log gamma⁻¹ / Real.log 3 := by
      rw [Real.log_inv]
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hg.le hg₁)) (by positivity)
    exact_mod_cast (hh.trans (Int.le_ceil _))
  have hs : (3 : ℝ) ^ (-(n₂ - m)) ≤ eps := by
    let j := omissionFirstWidth Chom eps
    have hdiff : j ≤ n₂ - m := by dsimp only [j, n₂]; omega
    refine (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hdiff)).trans ?_
    have hj : 4 * Real.log (eps ^ (-2 : ℤ)) / Real.log 3 ≤ (j : ℝ) := by
      refine (Int.le_ceil _).trans ?_
      exact_mod_cast (le_max_right _ _).trans (le_add_of_nonneg_right (by norm_num))
    have hj' := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mp hj
    rw [Real.log_zpow] at hj'
    have hlogε : Real.log eps ≤ 0 := Real.log_nonpos heps.1.le (heps.2.trans (by norm_num))
    rw [← Real.log_le_log_iff (zpow_pos (by norm_num) _) heps.1, Real.log_zpow, Int.cast_neg]
    norm_num at hj'
    linarith only [hj', hlogε]
  rw [hcount, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((omission_cover_factor_decay d Chom heps.1 hg m hn).trans hs)
    (Real.rpow_nonneg (by norm_num) _)

end SpontaneousStochasticity.Omit
