module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Conditional Jensen for the normalized local-stability weight. -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- Conditional Jensen against a weight which is measurable for the conditioning σ-algebra. -/
theorem stability_lintegral_mul_abs_condExp_le {α : Type*} {m m0 : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] (hm : m ≤ m0) {v : α → ℝ≥0∞} (hv : Measurable[m] v)
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫⁻ x, v x * ENNReal.ofReal |(μ[f|m]) x| ∂μ ≤ ∫⁻ x, v x * ENNReal.ofReal |f x| ∂μ := by
  have key {g : α → ℝ} (hg : Integrable g μ) :
      ∫⁻ x, v x * ENNReal.ofReal |g x| ∂μ =
        ∫⁻ x, v x ∂(μ.withDensity fun x ↦ ENNReal.ofReal |g x|).trim hm := by
    rw [lintegral_trim hm hv, lintegral_withDensity_eq_lintegral_mul₀
      hg.abs.aemeasurable.ennreal_ofReal (hv.mono hm le_rfl).aemeasurable]
    exact lintegral_congr fun x ↦ mul_comm _ _
  rw [key integrable_condExp, key hf]
  refine lintegral_mono' (Measure.le_iff.2 fun s hs ↦ ?_) le_rfl
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs),
    withDensity_apply _ (hm s hs),
    ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.abs.integrableOn
      (ae_of_all _ fun x ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn (ae_of_all _ fun x ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (setIntegral_abs_condExp_le hs f)

end AnomalousScaling.LocalStability
