module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Lowering the order of a moment

A bound `∫⁻ ‖x‖^p ≤ C` for a probability measure gives `∫⁻ ‖x‖^{p₀} ≤ 1 + |C|` for `0 ≤ p₀ ≤ p`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace IntermittentField

theorem pglaw_moment_low {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {p p₀ C : ℝ} (hp₀ : 0 ≤ p₀) (hp : p₀ ≤ p)
    (h : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p₀) ∂μ ≤ ENNReal.ofReal (1 + |C|) := by
  have hpt (x : E) : ENNReal.ofReal (‖x‖ ^ p₀) ≤ 1 + ENNReal.ofReal (‖x‖ ^ p) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total ‖x‖ 1 with hx | hx
    · linarith [Real.rpow_le_one (norm_nonneg x) hx hp₀, Real.rpow_nonneg (norm_nonneg x) p]
    · linarith [Real.rpow_le_rpow_of_exponent_le hx hp, Real.rpow_nonneg (norm_nonneg x) p₀]
  calc _ ≤ ∫⁻ x, (1 + ENNReal.ofReal (‖x‖ ^ p)) ∂μ := lintegral_mono hpt
    _ = 1 + ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + ENNReal.ofReal |C| := by
        gcongr
        exact h.trans (ENNReal.ofReal_le_ofReal (le_abs_self C))
    _ = ENNReal.ofReal (1 + |C|) := by
        rw [ENNReal.ofReal_add zero_le_one (abs_nonneg C), ENNReal.ofReal_one]

end IntermittentField
