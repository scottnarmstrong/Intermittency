module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-case estimate for powers of a sum -/

public section

namespace AZCondensed.Slopes

/-- Proposition 8.3 (sum power). Split at `w = v/p` to bound the power of a nonnegative sum. -/
theorem add_rpow_le_exp_mul_rpow_add_scaled_rpow {v w p : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hp : 2 ≤ p) :
    (v + w) ^ p ≤ Real.exp 1 * v ^ p + (2 * p * w) ^ p := by
  have hp0 : 0 < p := by linarith
  by_cases h : w ≤ v / p
  · have hbase : v + w ≤ v * Real.exp (1 / p) := calc
      v + w ≤ v + v / p := by linarith only [h]
      _ = v * (1 + 1 / p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((add_comm 1 (1 / p)).le.trans (Real.add_one_le_exp _)) hv
    calc
      _ ≤ (v * Real.exp (1 / p)) ^ p := Real.rpow_le_rpow (add_nonneg hv hw) hbase hp0.le
      _ = Real.exp 1 * v ^ p := by
        rw [Real.mul_rpow hv (Real.exp_nonneg _), ← Real.exp_mul, one_div_mul_cancel hp0.ne', mul_comm]
      _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  · have hvw : v ≤ p * w := by
      have := (div_lt_iff₀ hp0).mp (lt_of_not_ge h)
      linarith
    have hbase : v + w ≤ 2 * p * w := by
      nlinarith only [hvw, mul_nonneg (show 0 ≤ p - 1 by linarith) hw]
    exact (Real.rpow_le_rpow (add_nonneg hv hw) hbase hp0.le).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hv _)))

end AZCondensed.Slopes
