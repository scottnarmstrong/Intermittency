module

public import AZCondensed.Frozen.Defs.maximalHistory
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The bound of the history maximum by the final moment. -/

public section

open scoped ENNReal

namespace AZCondensed.Maximal

/-- Equation (6.29). The maximum of the rooted observation moments, including one, is bounded in
terms of the final moment under the history condition. -/
theorem history_max_rpow_le (S : ℤ → ℝ≥0∞) (n g₀ h : ℤ) (k : ℕ)
    (p : ℝ) (hp : 0 < p) (hist : maximalHistory S n g₀ h k) :
    let B := max 1 (⨆ a : Fin (k + 1), S (ladderScale g₀ h a) ^ (1 / p))
    B ^ p ≤ max 1 (2 * S (ladderScale g₀ h k)) ∧
      max 1 (2 * S (ladderScale g₀ h k)) ≤ 4 * S (ladderScale g₀ h k) := by
  intro B
  have hp' : 0 < 1 / p := one_div_pos.mpr hp
  have hb (a : Fin (k + 1)) : S (ladderScale g₀ h a) ≤ 2 * S (ladderScale g₀ h k) :=
    (le_max_right _ _).trans (hist.2 a k (by omega) le_rfl).1
  have hB : B ≤ (max 1 (2 * S (ladderScale g₀ h k))) ^ (1 / p) := by
    refine max_le ?_ (iSup_le fun a => ?_)
    · simpa only [ENNReal.one_rpow] using
        ENNReal.rpow_le_rpow (le_max_left (1 : ℝ≥0∞) (2 * S (ladderScale g₀ h k))) hp'.le
    · exact ENNReal.rpow_le_rpow ((hb a).trans (le_max_right _ _)) hp'.le
  constructor
  · have hh := ENNReal.rpow_le_rpow hB hp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hh
    exact hh
  · have hbase := hist.1.trans ((le_max_left _ _).trans (hist.2 k k le_rfl le_rfl).1)
    refine max_le ?_ (mul_le_mul' (by norm_num : (2 : ℝ≥0∞) ≤ 4) le_rfl)
    calc
      1 = 2 * (1 / 2 : ℝ≥0∞) := by
        rw [div_eq_mul_inv, one_mul, ENNReal.mul_inv_cancel] <;> norm_num
      _ ≤ 2 * (2 * S (ladderScale g₀ h k)) := mul_le_mul' le_rfl hbase
      _ = 4 * S (ladderScale g₀ h k) := by rw [← mul_assoc]; norm_num

end AZCondensed.Maximal
