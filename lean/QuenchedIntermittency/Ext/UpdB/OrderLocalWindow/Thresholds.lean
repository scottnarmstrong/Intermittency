module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Thresholds for `γ`

`sections/12-order.tex:496, 511` (Step 8.4): the number `J₀ = ⌈10 log₃ (1/γ)⌉`, and the gain
`exp (-c γ ^ (-3/4))`, which is larger than `A ^ p` at the orders `p ≤ Λ γ ^ (-1/2)`. -/

public section

namespace QuenchedIntermittency.OrderLocalWindow

/-- The number of scales `J₀ = ⌈10 log₃ (1/γ)⌉` below which the slope sum is bounded by the growth of the
second structure function. -/
@[expose] noncomputable def slopeDepth (γ : ℝ) : ℤ := ⌈10 * Real.logb 3 γ⁻¹⌉

theorem exists_slopeDepth_bounds : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    0 ≤ slopeDepth γ ∧ (3 : ℝ) ^ (-((slopeDepth γ : ℝ) / 2)) ≤ Real.sqrt γ ∧
      Real.sqrt γ * slopeDepth γ ≤ 1 := by
  refine ⟨(1 / 41) ^ 4, by positivity, fun γ hγ hle ↦ ?_⟩
  have hγ₁ : γ ≤ 1 := hle.trans (by norm_num)
  have hinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ).2 hγ₁
  have hL : 0 ≤ Real.logb 3 γ⁻¹ := Real.logb_nonneg (by norm_num) hinv
  have hJ : 10 * Real.logb 3 γ⁻¹ ≤ slopeDepth γ := Int.le_ceil _
  refine ⟨Int.ceil_nonneg (by positivity), ?_, ?_⟩
  · have h : (3 : ℝ) ^ (-((slopeDepth γ : ℝ) / 2)) ≤ 3 ^ (-Real.logb 3 γ⁻¹) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hJ, hL])
    rw [Real.rpow_neg three_pos.le (Real.logb _ _), Real.rpow_logb three_pos (by norm_num) (inv_pos.2 hγ), inv_inv] at h
    exact h.trans (Real.le_sqrt_of_sq_le (by nlinarith only [hγ, hγ₁]))
  · have h₁ : (slopeDepth γ : ℝ) ≤ 10 * Real.logb 3 γ⁻¹ + 1 := (Int.ceil_lt_add_one _).le
    have h₂ : Real.logb 3 γ⁻¹ ≤ Real.log γ⁻¹ := by
      rw [Real.logb]
      exact div_le_self (Real.log_nonneg hinv) ((Real.le_log_iff_exp_le three_pos).2
        (Real.exp_one_lt_d9.le.trans (by norm_num)))
    have h₃ : Real.log γ⁻¹ ≤ (γ⁻¹) ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div (inv_nonneg.2 hγ.le) (by norm_num)
    obtain ⟨y, hy⟩ : ∃ y, y = γ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have hy0 : 0 < y := hy ▸ Real.rpow_pos_of_pos hγ _
    rw [Real.inv_rpow hγ.le, ← hy] at h₃
    have hy1 : y ≤ 1 / 41 := by
      rw [hy]
      refine (Real.rpow_le_rpow hγ.le hle (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsq : Real.sqrt γ = y ^ 2 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le, Real.sqrt_eq_rpow]
      norm_num
    rw [hsq]
    calc y ^ 2 * slopeDepth γ ≤ y ^ 2 * (10 * (y⁻¹ / (1 / 4)) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [h₁, h₂, h₃]
      _ = 40 * y + y ^ 2 := by field_simp; norm_num
      _ ≤ 1 := by nlinarith only [hy0, hy1]

/-- The factor `exp (-c γ ^ (-3/4))` beats `A ^ p` at the orders `p ≤ Λ γ ^ (-1/2)`. -/
theorem exists_rare_factor_le {A Λ c K η : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hK : 0 < K)
    (hη : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, p ≤ Λ * γ ^ (-(1 / 2 : ℝ)) →
      A ^ p * Real.sqrt (K * Real.exp (-(c * γ ^ (-3 / 4 : ℝ)))) ≤ η := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  obtain ⟨B, hB⟩ : ∃ B, B = |Real.log (Real.sqrt K)| + |Real.log η| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max 1 (2 * (Λ * Real.log A + B) / c) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ le_max_left _ _
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  refine ⟨(Y⁻¹) ^ 4, by positivity, fun γ hγ hle p hp ↦ ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = γ ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have hYy : Y ≤ y := by
    have h : γ ^ (1 / 4 : ℝ) ≤ Y⁻¹ := by
      refine (Real.rpow_le_rpow hγ.le hle (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hy, Real.rpow_neg hγ.le]
    exact (le_inv_comm₀ hY0 (Real.rpow_pos_of_pos hγ _)).2 h
  have hy1 : 1 ≤ y := hY1.trans hYy
  have h2 : γ ^ (-(1 / 2 : ℝ)) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; norm_num
  have h3 : γ ^ (-3 / 4 : ℝ) = y ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; norm_num
  rw [h2] at hp
  rw [h3, Real.sqrt_mul hK.le, ← Real.exp_half, Real.rpow_def_of_pos hA0,
    ← Real.exp_log (Real.sqrt_pos.2 hK), ← Real.exp_add, ← Real.exp_add]
  refine (Real.le_log_iff_exp_le hη).1 ?_
  have h4 : 2 * (Λ * Real.log A + B) ≤ c * y := by
    have h := (div_le_iff₀ hc).1 ((le_max_right 1 _).trans (hY.symm.trans_le hYy))
    linarith only [h]
  have h5 : Real.log A * p ≤ Λ * Real.log A * y ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hp hlA
    linarith only [h]
  have h6 : (Λ * Real.log A + B) * y ^ 2 ≤ c * y ^ 3 / 2 := by
    have h := mul_le_mul_of_nonneg_right h4 (sq_nonneg y)
    linarith only [h]
  have h7 : B ≤ B * y ^ 2 := le_mul_of_one_le_right hB0 (one_le_pow₀ hy1)
  have h8 := le_abs_self (Real.log (Real.sqrt K))
  have h9 := neg_abs_le (Real.log η)
  linarith only [h5, h6, h7, h8, h9, hB]

end QuenchedIntermittency.OrderLocalWindow
