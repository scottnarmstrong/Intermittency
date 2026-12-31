module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential moment on the exceptional shell event

The estimate at `sections/07-root.tex:407` follows from a single high
moment of the shell column. The logarithm is normalized by the event
threshold, so on the event its argument is at most twice the normalized
column.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The expected exponential of the truncated logarithm is close to one when
the shell column has a sufficiently small high moment. -/
theorem countA_lintegral_exp_log_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ ω, 0 ≤ X ω) {t r b : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hbr : b ≤ r)
    (hLp : eLpNorm X (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (t / 4)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (b * (if t < X ω then Real.log (1 + X ω / t) else 0))) ∂μ ≤
      ENNReal.ofReal (1 + (1 / 2 : ℝ) ^ r) := by
  classical
  have hr₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr₀ ENNReal.ofReal_ne_top hX.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le] at hLp
  have hmoment := ENNReal.rpow_le_rpow hLp hr.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le] at hmoment
  have hpoint (ω : Ω) : ENNReal.ofReal
      (Real.exp (b * (if t < X ω then Real.log (1 + X ω / t) else 0))) ≤
        1 + ENNReal.ofReal ((2 / t) ^ r) * ‖X ω‖ₑ ^ r := by
    by_cases h : t < X ω
    · rw [ite_eq_left h]
      have hxt : 1 ≤ X ω / t := (one_le_div ht).2 h.le
      have hxx : 1 + X ω / t ≤ (2 / t) * X ω := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        linarith only [hxt]
      have hpos : 0 < 1 + X ω / t := by linarith only [hxt]
      have hp : Real.exp (b * Real.log (1 + X ω / t)) = (1 + X ω / t) ^ b := by
        rw [Real.rpow_def_of_pos hpos, mul_comm b]
      rw [hp, Real.enorm_of_nonneg (hX₀ ω), ENNReal.ofReal_rpow_of_nonneg (hX₀ ω) hr.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), ← Real.mul_rpow (by positivity) (hX₀ ω)]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hxt]) hbr).trans ?_
      exact Real.rpow_le_rpow hpos.le hxx hr.le
    · rw [ite_eq_right h, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_self_add
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (hX.enorm.pow_const _)]
  refine (add_le_add_right (mul_le_mul_right hmoment _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), ← Real.mul_rpow
    (by positivity) (show 0 ≤ t / 4 by positivity),
    show (2 / t) * (t / 4) = (1 / 2 : ℝ) by field_simp; norm_num,
    ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (by norm_num) _), ENNReal.ofReal_one]

end AnomalousScaling.Root
