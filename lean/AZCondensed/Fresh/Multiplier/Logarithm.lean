module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Logarithmic corrections and exponentiating bounded logarithmic errors. -/

public section

namespace AZCondensed.Fresh.Multiplier

/-- On the half-line above one the variation of log minus the identity is
controlled by the distance from one and the distance between the arguments. -/
theorem abs_log_sub_log_sub_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b - (a - b)| ≤ (max a b - 1) * |a - b| := by
  have aux (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x) :
      |Real.log x - Real.log y - (x - y)| ≤ (x - 1) * (x - y) := by
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hupper := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne', div_sub_one hy0.ne'] at hupper
    have hle : Real.log x - Real.log y ≤ x - y := hupper.trans
      (div_le_self (sub_nonneg.mpr hyx) hy)
    have hlower := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne', div_sub_one hx0.ne'] at hlower
    have hlo : (x - y) / x ≤ Real.log x - Real.log y := by
      rw [← neg_sub x y, neg_div] at hlower
      linarith only [hlower]
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    calc
      _ ≤ (x - y) - (x - y) / x := by linarith only [hlo]
      _ = (x - 1) * ((x - y) / x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_self (sub_nonneg.mpr hyx) hx) (sub_nonneg.mpr hx)
  rcases le_total b a with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux a b ha hb h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),
      show Real.log a - Real.log b - (a - b) = -(Real.log b - Real.log a - (b - a)) by ring,
      abs_neg, neg_sub]
    exact aux b a hb ha h

/-- Exponentiation on a bounded range of positive moments. -/
theorem abs_sub_le_max_mul_abs_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ max a b * |Real.log a - Real.log b| := by
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (_hyx : y ≤ x) :
      x - y ≤ x * (Real.log x - Real.log y) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne', div_sub_one hx.ne'] at h
    have hh := (le_div_iff₀ hx).mp h
    linarith only [hh]
  rcases le_total b a with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb h))]
    exact aux a b ha hb h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha h)), neg_sub, neg_sub]
    exact aux b a hb ha h

end AZCondensed.Fresh.Multiplier
