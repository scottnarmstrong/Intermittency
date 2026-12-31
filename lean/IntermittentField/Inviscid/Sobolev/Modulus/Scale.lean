module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# From the continuous modulus to the dyadic one (07:244)

For `0 < r ≤ 2^{-l}` one has `r^γ √(1+|log r|) ≤ (1+1/γ) 2^{-γl} √(1+l)`: with `s = r 2^l ∈ (0,1]`,
`r^γ = s^γ 2^{-γl}`, `1 + |log r| ≤ (1+l)(1+|log s|)` and `s^γ (1 + |log s|) ≤ 1 + 1/γ`.
-/

public section

namespace IntermittentField

/-- `r^γ √(1+|log r|) ≤ (1+1/γ) 2^{-γl} √(1+l)` for `0 < r ≤ 2^{-l}`. -/
theorem ivsob_log_modulus_le_dyadic {γ r : ℝ} (hγ : 0 < γ) (l : ℕ) (hr : 0 < r)
    (hrl : r ≤ (2 : ℝ)⁻¹ ^ l) :
    r ^ γ * Real.sqrt (1 + |Real.log r|) ≤
      (1 + 1 / γ) * ((2 : ℝ) ^ (-γ * (l : ℝ)) * Real.sqrt (1 + (l : ℝ))) := by
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  set s : ℝ := r * 2 ^ l with hs
  have hs0 : 0 < s := mul_pos hr h2l
  have hs1 : s ≤ 1 := by
    calc s ≤ (2 : ℝ)⁻¹ ^ l * 2 ^ l := mul_le_mul_of_nonneg_right hrl h2l.le
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hpow : (2 : ℝ)⁻¹ ^ l = (2 : ℝ) ^ (-(l : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hr_eq : r = s * (2 : ℝ)⁻¹ ^ l := by
    rw [hs, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
  have hrγ : r ^ γ = s ^ γ * (2 : ℝ) ^ (-γ * (l : ℝ)) := by
    rw [hr_eq, Real.mul_rpow hs0.le (by positivity), hpow, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hr1 : r ≤ 1 := hrl.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hlogr : |Real.log r| ≤ |Real.log s| + l := by
    have h1 : Real.log r = Real.log s - l * Real.log 2 := by
      rw [hr_eq, Real.log_mul hs0.ne' (by positivity), Real.log_pow, Real.log_inv]; ring
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [abs_of_nonpos (Real.log_nonpos hr.le hr1), abs_of_nonpos (Real.log_nonpos hs0.le hs1), h1]
    nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l), mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hsq : Real.sqrt (1 + |Real.log r|) ≤ Real.sqrt (1 + (l : ℝ)) * (1 + |Real.log s|) := by
    have h1 : 1 + |Real.log r| ≤ (1 + (l : ℝ)) * (1 + |Real.log s|) := by
      nlinarith [abs_nonneg (Real.log s), (Nat.cast_nonneg l : (0 : ℝ) ≤ l),
        mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) (abs_nonneg (Real.log s))]
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg (Real.log s)]⟩)
      (Real.sqrt_nonneg _)
  have hlog : s ^ γ * |Real.log s| ≤ 1 / γ := by
    have h := Real.log_le_rpow_div (x := 1 / s) (by positivity) hγ
    have hneg : |Real.log s| = Real.log (1 / s) := by
      rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hs0.le hs1)]
    rw [hneg, one_div, Real.inv_rpow hs0.le] at *
    calc s ^ γ * Real.log s⁻¹ ≤ s ^ γ * ((s ^ γ)⁻¹ / γ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 / γ := by field_simp
  have hsγ : s ^ γ ≤ 1 := Real.rpow_le_one hs0.le hs1 hγ.le
  have key : s ^ γ * (1 + |Real.log s|) ≤ 1 + 1 / γ := by nlinarith
  calc r ^ γ * Real.sqrt (1 + |Real.log r|)
      ≤ (s ^ γ * (2 : ℝ) ^ (-γ * (l : ℝ))) * (Real.sqrt (1 + (l : ℝ)) * (1 + |Real.log s|)) := by
        rw [hrγ]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (s ^ γ * (1 + |Real.log s|)) * ((2 : ℝ) ^ (-γ * (l : ℝ)) * Real.sqrt (1 + (l : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right key (by positivity)

end IntermittentField
