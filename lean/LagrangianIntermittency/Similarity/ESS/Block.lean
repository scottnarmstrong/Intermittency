module

public import AnomalousScaling.Frozen.Defs.blockLength

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The block length along `γ → 0` (`sections/04:11`)

For `κ = 3/4`, along `γ → 0+` the block length `h = ⌈κ |log₃ γ|⌉` tends to infinity, `γ h → 0`,
and so `p ≤ c (γ h)^{-1/2}` eventually, for every fixed `p` and `c > 0`. -/

public section

open Filter Topology AnomalousScaling

namespace LagrangianIntermittency.ESS

/-- `p ≤ c x^{-1/2}` as soon as `(p/c)² x ≤ 1`. -/
theorem le_mul_rpow_neg_half_of_sq_le {p c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (h : (p / c) ^ 2 * x ≤ 1) : p ≤ c * x ^ (-(1 / 2 : ℝ)) := by
  have h1 : (p / c) * Real.sqrt x ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hx.le]; simpa using h
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hx)]
  rwa [div_mul_eq_mul_div, div_le_one hc] at h1

variable {γ : ℕ → ℝ}

/-- Along `γ → 0+`, `h = ⌈(3/4)|log₃ γ|⌉ → ∞` and `γ h → 0`. -/
theorem tendsto_blockLength (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun N ↦ (blockLength (3 / 4) (γ N) : ℝ)) atTop atTop ∧
      Tendsto (fun N ↦ γ N * (blockLength (3 / 4) (γ N) : ℝ)) atTop (𝓝 0) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpos : Tendsto γ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hγ0, .of_forall hγ⟩
  constructor
  · have h1 : Tendsto (fun N ↦ 3 / 4 * (-Real.log (γ N) / Real.log 3)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by norm_num) (Tendsto.atTop_div_const hl3 ?_)
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hpos)
    refine tendsto_atTop_mono (fun N ↦ ?_) h1
    have h2 := Int.le_ceil (3 / 4 * |Real.logb 3 (γ N)|)
    have h3 : -Real.log (γ N) / Real.log 3 ≤ |Real.logb 3 (γ N)| := by
      rw [Real.logb, neg_div]; exact neg_le_abs _
    unfold blockLength
    linarith
  · have h1 : Tendsto (fun N ↦ γ N * Real.log (γ N)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp hγ0
    have h2 : Tendsto (fun N ↦ 3 / 4 * |γ N * Real.log (γ N)| / Real.log 3 + γ N) atTop (𝓝 0) := by
      simpa using (((h1.abs.const_mul (3 / 4)).div_const (Real.log 3)).add hγ0)
    refine squeeze_zero (fun N ↦ mul_nonneg (hγ N).le ?_) (fun N ↦ ?_) h2
    · exact_mod_cast Int.ceil_nonneg (by positivity)
    · have h3 := Int.ceil_lt_add_one (3 / 4 * |Real.logb 3 (γ N)|)
      have h4 : γ N * |Real.logb 3 (γ N)| = |γ N * Real.log (γ N)| / Real.log 3 := by
        rw [Real.logb, abs_div, abs_of_pos hl3, abs_mul, abs_of_pos (hγ N)]; ring
      have h5 := mul_le_mul_of_nonneg_left h3.le (hγ N).le
      unfold blockLength
      have h6 : 3 / 4 * |γ N * Real.log (γ N)| / Real.log 3 =
          3 / 4 * (γ N * |Real.logb 3 (γ N)|) := by rw [h4]; ring
      linarith

end LagrangianIntermittency.ESS
