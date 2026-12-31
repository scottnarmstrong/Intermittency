module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Spatial averaging of moment bounds

Uniform estimates for the spatial sections imply the same moment estimate
for a probability average; it is used for the local gradient weights in the
cross term.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {ν : Measure X} [SFinite μ] [IsProbabilityMeasure ν]

/-- Integrating in space against a probability measure preserves a uniform moment bound. -/
theorem eLpNorm'_spatialAverage_le {F : Ω × X → E} (hF : StronglyMeasurable F)
    {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ᵐ x ∂ν, eLpNorm' (fun ω ↦ F (ω, x)) q μ ≤ B) :
    eLpNorm' (fun ω ↦ ∫ x, F (ω, x) ∂ν) q μ ≤ B := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp (ω : Ω) : ‖∫ x, F (ω, x) ∂ν‖ₑ ^ q ≤ ∫⁻ x, ‖F (ω, x)‖ₑ ^ q ∂ν := by
    have hg : AEStronglyMeasurable (fun x ↦ F (ω, x)) ν :=
      (hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := fun x ↦ F (ω, x))
      (show 1 ≤ ENNReal.ofReal q by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)
    rw [eLpNorm_one_eq_lintegral_enorm hg,
      eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hq0.le, eLpNorm'_eq_lintegral_enorm] at h
    have hs := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans h) hq0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hs
  rw [eLpNorm'_eq_lintegral_enorm, one_div, ENNReal.rpow_inv_le_iff hq0]
  have hm : Measurable fun p : Ω × X ↦ ‖F p‖ₑ ^ q := hF.enorm.pow_const q
  calc
    (∫⁻ ω, ‖∫ x, F (ω, x) ∂ν‖ₑ ^ q ∂μ) ≤ ∫⁻ ω, ∫⁻ x, ‖F (ω, x)‖ₑ ^ q ∂ν ∂μ :=
      lintegral_mono hp
    _ = ∫⁻ x, ∫⁻ ω, ‖F (ω, x)‖ₑ ^ q ∂μ ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ : X, B ^ q ∂ν := by
      refine lintegral_mono_ae (hB.mono fun x hx ↦ ?_)
      rwa [eLpNorm'_eq_lintegral_enorm, one_div, ENNReal.rpow_inv_le_iff hq0] at hx
    _ = B ^ q := by rw [lintegral_const, measure_univ, mul_one]

end AnomalousScaling.TwoLevel
