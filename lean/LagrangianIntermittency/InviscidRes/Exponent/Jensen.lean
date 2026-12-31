module

public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Jensen's inequality for the lower average (`sections/06-floor.tex:97`, Step 2)

For a concave power `0 < s ≤ 1` and any function `g : α → ℝ≥0∞` (no measurability), any measure:
`⨍⁻ g^s ≤ (⨍⁻ g)^s`. The lower integral of `g^s` is attained by a measurable minorant `h`, and
Hölder is applied to `h^{1/s}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

/-- Jensen's inequality for `x ↦ x^s` on `ℝ≥0∞` with `0 < s ≤ 1` and the lower average. -/
theorem lrexp_laverage_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ≥0∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ⨍⁻ x, g x ^ s ∂μ ≤ (⨍⁻ x, g x ∂μ) ^ s := by
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · simp [Measure.measure_univ_eq_zero.1 h0, laverage_zero_measure, hs0]
  rcases eq_or_ne (μ Set.univ) ⊤ with ht | ht
  · simp [laverage_eq', ht, hs0]
  have : NeZero μ := ⟨Measure.measure_univ_ne_zero.1 h0⟩
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 ht⟩
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := by
    refine ⟨?_⟩
    simp
  rw [laverage_eq', laverage_eq']
  set ν : Measure α := (μ Set.univ)⁻¹ • μ
  obtain ⟨h, hm, hle, hint⟩ := exists_measurable_le_lintegral_eq ν (fun x ↦ g x ^ s)
  have hk : ∀ x, h x ^ (1 / s) ≤ g x := fun x ↦ by
    calc h x ^ (1 / s) ≤ (g x ^ s) ^ (1 / s) := ENNReal.rpow_le_rpow (hle x) (by positivity)
      _ = g x := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
  have hkm : Measurable fun x ↦ h x ^ (1 / s) := hm.pow_const _
  have key : ∫⁻ x, h x ∂ν ≤ (∫⁻ x, h x ^ (1 / s) ∂ν) ^ s := by
    rcases hs1.eq_or_lt with rfl | hs
    · simp
    have hc : (1 / s).HolderConjugate (1 / (1 - s)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hs0).2 hs, ?_⟩
      field_simp
      ring
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc (f := h) (g := fun _ ↦ 1) hm.aemeasurable
      aemeasurable_const
    simpa only [Pi.mul_apply, mul_one, one_div, inv_inv, ENNReal.one_rpow, lintegral_const,
      measure_univ, ENNReal.one_rpow, ENNReal.rpow_one] using this
  calc ∫⁻ x, g x ^ s ∂ν = ∫⁻ x, h x ∂ν := hint
    _ ≤ (∫⁻ x, h x ^ (1 / s) ∂ν) ^ s := key
    _ ≤ (∫⁻ x, g x ∂ν) ^ s := ENNReal.rpow_le_rpow (lintegral_mono hk) hs0.le

end LagrangianIntermittency
