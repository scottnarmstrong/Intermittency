module

public import AZCondensed.Frozen.Defs.blockLength
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # The order range in Section 5

The square-root estimates for the upper endpoint of the moment range.
-/

public section

namespace AZCondensed.Maximal

/-- Equation (6.1). The order range bounds both the scaled order and the square root of the order
times the disorder strength. -/
theorem order_range_bounds {γ p : ℝ} (hγ : 0 < γ) (hγmax : γ ≤ 1 / 4)
    (_hp : 2 ≤ p) (hrange : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ)) :
    p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-1 / 2 : ℝ) ∧
      Real.sqrt (p * γ) ≤ (γ / (blockLength γ : ℝ)) ^ (1 / 4 : ℝ) := by
  have hh : 0 < (blockLength γ : ℝ) := by
    exact Int.cast_pos.2 (Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne)))
  have hfirst : p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-1 / 2 : ℝ) := by
    have hr := mul_le_mul_of_nonneg_right hrange (Real.sqrt_nonneg γ)
    rw [Real.mul_rpow hγ.le hh.le, Real.sqrt_eq_rpow,
      mul_right_comm, ← Real.rpow_add hγ] at hr
    norm_num at hr
    simpa only [Real.sqrt_eq_rpow, neg_div] using hr
  refine ⟨hfirst, ?_⟩
  have hscaled : p * γ ≤ Real.sqrt γ * (blockLength γ : ℝ) ^ (-1 / 2 : ℝ) := by
    calc
      _ = p * Real.sqrt γ * Real.sqrt γ := by rw [mul_assoc, Real.mul_self_sqrt hγ.le]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hfirst (Real.sqrt_nonneg γ)).trans_eq (mul_comm _ _)
  calc
    _ ≤ Real.sqrt (Real.sqrt γ * (blockLength γ : ℝ) ^ (-1 / 2 : ℝ)) :=
      Real.sqrt_le_sqrt hscaled
    _ = _ := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg γ), Real.sqrt_eq_rpow γ,
        Real.sqrt_eq_rpow (γ ^ (1 / 2 : ℝ)), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hγ.le, ← Real.rpow_mul hh.le, Real.div_rpow hγ.le hh.le]
      norm_num
      rw [Real.rpow_neg hh.le, div_eq_mul_inv]
      exact (div_eq_mul_inv _ _).symm
