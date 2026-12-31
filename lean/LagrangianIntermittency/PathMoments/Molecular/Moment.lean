module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The logarithm of the moment in the molecular regime (`sections/09-path.tex:160`)

From `c^p 3^{γA(m−n)(1 − C/h)} ≤ 3^{−np} S ≤ (C√p)^p 3^{γA(m−n)(1 + C/h)}` it follows that
`∣log (3^{−mp} S) + (p − γA)(m − n) log 3∣ ≤ (CγA/h)(m − n) log 3 + p (∣log c∣ + ∣log (C√p)∣)`. -/

public section

namespace LagrangianIntermittency.PathMoments

theorem ljmol_log_moment {c C A γ h p S : ℝ} {n m : ℤ} (hc : 0 < c) (hC : 0 < C) (hp : 0 < p)
    (hlo : c ^ p * (3 : ℝ) ^ (γ * A * ((m : ℝ) - n) * (1 + -1 * C / h)) ≤
      (3 : ℝ) ^ (-(n : ℝ) * p) * S)
    (hhi : (3 : ℝ) ^ (-(n : ℝ) * p) * S ≤
      (C * Real.sqrt p) ^ p * (3 : ℝ) ^ (γ * A * ((m : ℝ) - n) * (1 + 1 * C / h))) :
    |Real.log ((3 : ℝ) ^ (-(m : ℝ) * p) * S) + (p - γ * A) * (((m : ℝ) - n) * Real.log 3)| ≤
      C * γ * A / h * (((m : ℝ) - n) * Real.log 3) + p * (|Real.log c| + |Real.log (C * Real.sqrt p)|) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hlo0 : 0 < c ^ p * (3 : ℝ) ^ (γ * A * ((m : ℝ) - n) * (1 + -1 * C / h)) := by positivity
  have hrS : 0 < (3 : ℝ) ^ (-(n : ℝ) * p) * S := hlo0.trans_le hlo
  have hS : 0 < S := (pos_of_mul_pos_right hrS (Real.rpow_pos_of_pos h3 _).le)
  have e1 : Real.log ((3 : ℝ) ^ (-(m : ℝ) * p) * S) =
      -(((m : ℝ) - n) * p) * Real.log 3 + Real.log ((3 : ℝ) ^ (-(n : ℝ) * p) * S) := by
    have : (3 : ℝ) ^ (-(m : ℝ) * p) * S =
        (3 : ℝ) ^ (-(((m : ℝ) - n) * p)) * ((3 : ℝ) ^ (-(n : ℝ) * p) * S) := by
      rw [← mul_assoc, ← Real.rpow_add h3]; congr 2; ring
    rw [this, Real.log_mul (Real.rpow_pos_of_pos h3 _).ne' hrS.ne', Real.log_rpow h3]
  have hl := Real.log_le_log hlo0 hlo
  have hh := Real.log_le_log hrS hhi
  rw [Real.log_mul (Real.rpow_pos_of_pos hc _).ne' (Real.rpow_pos_of_pos h3 _).ne',
    Real.log_rpow hc, Real.log_rpow h3] at hl
  rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos hC hs) _).ne' (Real.rpow_pos_of_pos h3 _).ne',
    Real.log_rpow (mul_pos hC hs), Real.log_rpow h3] at hh
  rw [e1]
  have a1 := neg_abs_le (Real.log c)
  have a2 := le_abs_self (Real.log (C * Real.sqrt p))
  have a3 := abs_nonneg (Real.log c)
  have a4 := abs_nonneg (Real.log (C * Real.sqrt p))
  have e2 : C * γ * A / h * (((m : ℝ) - n) * Real.log 3) =
      γ * A * ((m : ℝ) - n) * (C / h) * Real.log 3 := by ring
  have e3 : γ * A * ((m : ℝ) - n) * (1 + -1 * C / h) * Real.log 3 =
      γ * A * ((m : ℝ) - n) * Real.log 3 - γ * A * ((m : ℝ) - n) * (C / h) * Real.log 3 := by ring
  have e4 : γ * A * ((m : ℝ) - n) * (1 + 1 * C / h) * Real.log 3 =
      γ * A * ((m : ℝ) - n) * Real.log 3 + γ * A * ((m : ℝ) - n) * (C / h) * Real.log 3 := by ring
  rw [abs_le]
  have hp' := hp.le
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1 hp', mul_le_mul_of_nonneg_left a2 hp',
    mul_nonneg hp' a3, mul_nonneg hp' a4]

end LagrangianIntermittency.PathMoments
