module

public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Slopes.Real.CovarianceAbsorption
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorption of the powers of the block length in the slope error -/

public section

open Filter Set
open scoped Topology

namespace AZCondensed.Slopes

/-- Uniform arithmetic in (8.19), with a smallness threshold independent of the moment orders. -/
theorem exists_slope_error_absorption :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ 1 / 256 →
    ∀ q : ℝ, 1 ≤ q →
    γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q)) ≤
      Real.sqrt (q * γ / blockLength γ) := by
  have ht := covariance_prefactor_le_and_tendsto_zero.2
  obtain ⟨δ, hδ, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγ₀ p hp hpg q hq
  let h : ℝ := blockLength γ
  have hγmax : γ ≤ 1 / 4 := hγ₀.trans (min_le_right _ _)
  have hh : 1 ≤ h := by
    have H := Int.ceil_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 3 / 4)
      (abs_pos.mpr (Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ (by linarith)).ne))
    change (1 : ℝ) ≤ (blockLength γ : ℝ)
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ from H)
  have hh0 : 0 < h := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hpg' : p ^ 2 * γ * h ≤ 1 / 256 := hpg
  have hps : p * Real.sqrt γ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hγ.le]
    calc
      _ ≤ p ^ 2 * γ * h := by nlinarith only [hh, mul_nonneg (sq_nonneg p) hγ.le]
      _ ≤ 1 ^ 2 := hpg'.trans (by norm_num)
  have H := pow_le_pow_left₀ (show 0 ≤ h ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ) by positivity)
    (hsmall ⟨hγ, hγ₀.trans (min_le_left _ _)⟩).le 5
  rw [mul_pow, ← Real.rpow_natCast (h ^ (21 / 5 : ℝ)), ← Real.rpow_mul hh0.le,
    ← Real.rpow_natCast (γ ^ (1 / 10 : ℝ)), ← Real.rpow_mul hγ.le] at H
  norm_num at H
  have hsmall' : h ^ 9 * Real.sqrt γ ≤ 1 / 4 := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ h ^ (21 : ℕ) * γ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh (by norm_num)) (by positivity)
      _ ≤ 1 / 4 := H.trans (by norm_num)
  have hB : h ^ 9 * p * γ ≤ 1 / 4 := calc
    _ = (h ^ 9 * Real.sqrt γ) * (p * Real.sqrt γ) := by
      rw [show (h ^ 9 * Real.sqrt γ) * (p * Real.sqrt γ) =
        h ^ 9 * p * (Real.sqrt γ * Real.sqrt γ) by ring, Real.mul_self_sqrt hγ.le]
    _ ≤ (1 / 4) * 1 := mul_le_mul hsmall' hps (by positivity) (by norm_num)
    _ = _ := by ring
  have hfirst : γ * p * Real.sqrt h ≤ Real.sqrt (q * γ) / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hh0.le, div_pow, Real.sq_sqrt (mul_nonneg hq0 hγ.le)]
    calc
      _ = γ * (p ^ 2 * γ * h) := by ring
      _ ≤ γ * (1 / 256) := mul_le_mul_of_nonneg_left hpg' hγ.le
      _ ≤ q * γ / 2 ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hq hγ.le, hγ]
  have hsecond : γ * h ^ 4 * Real.sqrt (p * q) * Real.sqrt h ≤ Real.sqrt (q * γ) / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hh0.le,
      Real.sq_sqrt (mul_nonneg hp0 hq0), div_pow, Real.sq_sqrt (mul_nonneg hq0 hγ.le)]
    calc
      _ = q * γ * (h ^ 9 * p * γ) := by ring
      _ ≤ q * γ * (1 / 4) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by ring
  have hsum : γ * (p + h ^ 4 * Real.sqrt (p * q)) * Real.sqrt h ≤ Real.sqrt (q * γ) := by
    linarith only [hfirst, hsecond, show γ * (p + h ^ 4 * Real.sqrt (p * q)) * Real.sqrt h =
      γ * p * Real.sqrt h + γ * h ^ 4 * Real.sqrt (p * q) * Real.sqrt h by ring]
  exact ((le_div_iff₀ (Real.sqrt_pos.2 hh0)).2 hsum).trans_eq
    (Real.sqrt_div (mul_nonneg hq0 hγ.le) h).symm

end AZCondensed.Slopes
