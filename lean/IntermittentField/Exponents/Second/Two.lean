module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponent from a two-sided power bound (Theorem 3.4(c), 08:240-266)

`extwo_tendsto_of_bounds`: `c (N+2)^{-C} 3^{γN} ≤ S_N ≤ C (N+2)^C 3^{γN}` gives `log_3 S_N / N → γ`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

theorem extwo_logb_div_tendsto :
    Tendsto (fun k : ℕ ↦ Real.logb 3 ((k : ℝ) + 4) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
    ((tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop))
  have h' := h.div_const (Real.log 3)
  simp only [zero_div] at h'
  refine h'.congr fun k ↦ ?_
  simp only [Function.comp, pow_one, one_mul, Real.logb]
  ring_nf

/-- A two-sided power bound gives the exponent: `c (N+2)^{-C} 3^{γN} ≤ S_N ≤ C (N+2)^C 3^{γN}` implies
`log_3 S_N / N → γ`. -/
theorem extwo_tendsto_of_bounds {S : ℕ → ℝ} {γ c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ k : ℕ, c * ((k : ℝ) + 4) ^ (-C) * (3 : ℝ) ^ (γ * ((k : ℝ) + 2)) ≤ S k)
    (hu : ∀ k : ℕ, S k ≤ C * ((k : ℝ) + 4) ^ C * (3 : ℝ) ^ (γ * ((k : ℝ) + 2))) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 (S k) / ((k : ℝ) + 2)) atTop (𝓝 γ) := by
  have hx : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 4 := fun k ↦ by positivity
  have hn : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 2 := fun k ↦ by positivity
  have hlog : ∀ (a : ℝ) (p : ℝ) (k : ℕ), 0 < a → Real.logb 3 (a * ((k : ℝ) + 4) ^ p * (3 : ℝ) ^ (γ * ((k : ℝ) + 2))) =
      Real.logb 3 a + p * Real.logb 3 ((k : ℝ) + 4) + γ * ((k : ℝ) + 2) := fun a p k ha ↦ by
    have h1 : 0 < ((k : ℝ) + 4) ^ p := Real.rpow_pos_of_pos (hx k) p
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul ha.ne' h1.ne',
      Real.logb_rpow_eq_mul_logb_of_pos (hx k), Real.logb_rpow (by norm_num) (by norm_num)]
  have hlim : ∀ (a p : ℝ), Tendsto (fun k : ℕ ↦ (Real.logb 3 a + p * Real.logb 3 ((k : ℝ) + 4) +
      γ * ((k : ℝ) + 2)) / ((k : ℝ) + 2)) atTop (𝓝 γ) := fun a p ↦ by
    have h1 : Tendsto (fun k : ℕ ↦ Real.logb 3 a / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := (extwo_logb_div_tendsto.const_mul p)
    have h3 := (h1.add h2).add_const γ
    simp only [add_zero, mul_zero, zero_add] at h3
    refine h3.congr fun k ↦ ?_
    field_simp [(hn k).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim c (-C)) (hlim C C) (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [← hlog c (-C) k hc]
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num) (by positivity) (hl k)) (hn k).le
  · rw [← hlog C C k hC]
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num)
      (lt_of_lt_of_le (by positivity) (hl k)) (hu k)) (hn k).le

end

end IntermittentField
