module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.Order.Field

/-! # The parameters of §13: small-`γ` asymptotics

`γ^a → 0`, `γ^{-c} → ∞` and `γ^a |log γ|^b → 0` as `γ → 0+` for `a, b, c > 0`. -/

public section

namespace LagrangianIntermittency.Invariance

open Filter Topology Real

/-- `γ^a → 0` as `γ → 0+`. -/
theorem ltpar_tendsto_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun γ : ℝ ↦ γ ^ a) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow ha.ne'] using
    ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

/-- `γ^{-c} → ∞` as `γ → 0+`. -/
theorem ltpar_tendsto_rpow_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun γ : ℝ ↦ γ ^ (-c)) (𝓝[>] 0) atTop := by
  have := (tendsto_rpow_atTop hc).comp tendsto_inv_nhdsGT_zero
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  simp [Function.comp, Real.inv_rpow hγ.le, Real.rpow_neg hγ.le]

/-- `γ^a |log γ|^b → 0` as `γ → 0+`, for `a, b > 0`. -/
theorem ltpar_tendsto_rpow_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun γ : ℝ ↦ γ ^ a * |Real.log γ| ^ b) (𝓝[>] 0) (𝓝 0) := by
  have h := Filter.Tendsto.rpow_const (p := b)
    ((tendsto_log_mul_rpow_nhdsGT_zero (r := a / b) (by positivity)).abs) (Or.inr hb.le)
  rw [abs_zero, Real.zero_rpow hb.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hγ _), Real.mul_rpow (abs_nonneg _)
    (by positivity), ← Real.rpow_mul hγ.le, div_mul_cancel₀ _ hb.ne', mul_comm]

end LagrangianIntermittency.Invariance
