module

public import AZCondensed.Frozen.Defs.blockLength
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorption of the slope covariance prefactor

The logarithmic limit uses the ceiling and logarithm comparison.

Adapted from `AnomalousScaling/Common/Range/Arithmetic.lean`.
-/

public section

open Filter
open scoped Topology

namespace AZCondensed.Slopes

private theorem blockLength_cast_nonneg (γ : ℝ) : 0 ≤ (blockLength γ : ℝ) := by
  unfold blockLength
  exact (mul_nonneg (by norm_num) (abs_nonneg _)).trans (Int.le_ceil _)

/-- Proposition 8.4 (covariance absorption). The logarithmic prefactor is bounded by a quantity
tending to zero uniformly in the power. The bound holds even without the upper restriction on the
local range of powers. -/
theorem covariance_prefactor_le_and_tendsto_zero :
    (∀ γ : ℝ, 0 < γ → ∀ p : ℝ, 2 ≤ p →
      let h : ℝ := blockLength γ
      h ^ 4 / Real.sqrt p * Real.sqrt (min 1 (p ^ (5 / 2 : ℝ) * h * Real.sqrt γ)) ≤
        h ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ)) ∧
    Tendsto (fun γ : ℝ ↦ (blockLength γ : ℝ) ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro γ hγ p hp h
    have hh : 0 ≤ h := blockLength_cast_nonneg γ
    have hp0 : 0 < p := by linarith only [hp]
    let s : ℝ := p ^ (5 / 2 : ℝ) * h * Real.sqrt γ
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hmin : 0 ≤ min 1 s := le_min zero_le_one hs
    have hroot : Real.sqrt (min 1 s) ≤ s ^ (1 / 5 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_ge' hmin (min_le_left _ _)
        (by norm_num) (by norm_num)).trans
        (Real.rpow_le_rpow hmin (min_le_right _ _) (by norm_num))
    have hspow : s ^ (1 / 5 : ℝ) =
        Real.sqrt p * h ^ (1 / 5 : ℝ) * γ ^ (1 / 10 : ℝ) := by
      dsimp [s]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hp0.le _) hh) (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg hp0.le _) hh, ← Real.rpow_mul hp0.le,
        Real.sqrt_eq_rpow γ, ← Real.rpow_mul hγ.le, Real.sqrt_eq_rpow p]
      norm_num
    calc
      _ ≤ h ^ 4 / Real.sqrt p * s ^ (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = h ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ) := by
        rw [hspow]
        have hsq := (Real.sqrt_pos.mpr hp0).ne'
        have hhpow : h ^ 4 * h ^ (1 / 5 : ℝ) = h ^ (21 / 5 : ℝ) := by
          rw [← Real.rpow_natCast h 4, ← Real.rpow_add_of_nonneg hh (by norm_num) (by norm_num)]
          norm_num
        rw [← hhpow]
        field_simp
  · let B : ℝ := 3 / 4 / Real.log 3 + 1
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsmall := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (21 / 5 : ℝ)
      (show (-1 / 10 : ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
    have ht : Tendsto (fun γ : ℝ ↦ |Real.log γ| ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      refine hsmall.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with γ hγ
      rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.rpow_neg hγ.1.le, div_inv_eq_mul]
    have hupper : Tendsto (fun γ : ℝ ↦ B ^ (21 / 5 : ℝ) *
        (|Real.log γ| ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with γ hγ
      exact mul_nonneg (Real.rpow_nonneg (blockLength_cast_nonneg γ) _)
        (Real.rpow_nonneg hγ.1.le _)
    · filter_upwards [Ioc_mem_nhdsGT (Real.exp_pos (-1))] with γ hγ
      have hγ1 : γ ≤ 1 := hγ.2.trans (Real.exp_le_one_iff.mpr (by norm_num))
      have hlog1 : 1 ≤ |Real.log γ| := by
        have hlog := Real.log_le_log hγ.1 hγ.2
        rw [Real.log_exp] at hlog
        rw [abs_of_nonpos (Real.log_nonpos hγ.1.le hγ1)]
        linarith only [hlog]
      have hbound : (blockLength γ : ℝ) ≤ B * |Real.log γ| := calc
        _ ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| + 1 := (Int.ceil_lt_add_one _).le
        _ = (3 / 4 : ℝ) * (|Real.log γ| / Real.log 3) + 1 := by
          rw [Real.logb, abs_div, abs_of_pos hlog3]
        _ ≤ B * |Real.log γ| := by
          dsimp [B]
          have heq : (3 / 4 : ℝ) * (|Real.log γ| / Real.log 3) + |Real.log γ| =
              (3 / 4 / Real.log 3 + 1) * |Real.log γ| := by ring
          rw [← heq]
          linarith only [hlog1]
      calc
        _ ≤ (B * |Real.log γ|) ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (blockLength_cast_nonneg γ) hbound (by norm_num))
            (Real.rpow_nonneg hγ.1.le _)
        _ = _ := by rw [Real.mul_rpow hB (abs_nonneg _), mul_assoc]

end AZCondensed.Slopes
