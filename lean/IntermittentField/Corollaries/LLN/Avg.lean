module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Prod

/-! # Generic lemmas for the law of large numbers (Corollary 3.12(a), `06:154`)

Slices of an integrable function against the law of a `PMF` are integrable, the second moment of an average
over a finite set is the average of the products, and an `L²` bound from integrals of squares. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField.Corollaries.LLN

/-- The slices of a function integrable against `π.toMeasure ⊗ P` at the points of positive mass. -/
theorem integrable_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
    [MeasurableSingletonClass α] {P : Measure β} [SFinite P] (π : PMF α) {F : α × β → ℝ}
    (h : Integrable F (π.toMeasure.prod P)) {q : α} (hq : π q ≠ 0) :
    Integrable (fun ω ↦ F (q, ω)) P := by
  have := h.prod_right_ae
  rw [ae_iff_of_countable] at this
  exact this q (by rwa [PMF.toMeasure_apply_singleton π q (MeasurableSet.singleton _)])

/-- The second moment of an average over a finite set is the average of the products. -/
theorem integral_sq_avg {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T : Finset ι)
    (a : ι → Ω → ℝ) (hint : ∀ y₁ ∈ T, ∀ y₂ ∈ T, Integrable (fun ω ↦ a y₁ ω * a y₂ ω) P) :
    Integrable (fun ω ↦ ((∑ y ∈ T, a y ω) / T.card) ^ 2) P ∧
      ∫ ω, ((∑ y ∈ T, a y ω) / T.card) ^ 2 ∂P =
        ((T.card : ℝ) ^ 2)⁻¹ * ∑ y₁ ∈ T, ∑ y₂ ∈ T, ∫ ω, a y₁ ω * a y₂ ω ∂P := by
  have e : ∀ ω, ((∑ y ∈ T, a y ω) / T.card) ^ 2 =
      ((T.card : ℝ) ^ 2)⁻¹ * ∑ y₁ ∈ T, ∑ y₂ ∈ T, a y₁ ω * a y₂ ω := fun ω ↦ by
    rw [div_pow, sq (∑ y ∈ T, a y ω), Finset.sum_mul_sum, div_eq_inv_mul]
  simp only [e]
  refine ⟨(integrable_finsetSum _ fun y₁ h₁ ↦ integrable_finsetSum _ fun y₂ h₂ ↦
    hint y₁ h₁ y₂ h₂).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun y₁ h₁ ↦ integrable_finsetSum _ fun y₂ h₂ ↦
    hint y₁ h₁ y₂ h₂]
  congr 1
  refine Finset.sum_congr rfl fun y₁ h₁ ↦ ?_
  rw [integral_finsetSum _ fun y₂ h₂ ↦ hint y₁ h₁ y₂ h₂]

/-- The `L²` norm tends to zero when the integral of the square does. -/
theorem tendsto_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} {f : ℕ → Ω → ℝ}
    (hmeas : ∀ᶠ N in atTop, AEStronglyMeasurable (f N) (P N))
    (hint : ∀ᶠ N in atTop, Integrable (fun ω ↦ f N ω ^ 2) (P N))
    (h : Tendsto (fun N ↦ ∫ ω, f N ω ^ 2 ∂P N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (f N) 2 (P N)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N ↦ ENNReal.ofReal ((∫ ω, f N ω ^ 2 ∂P N) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (x ^ (1 / 2 : ℝ))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
    have h2 : Tendsto (fun N ↦ ENNReal.ofReal ((∫ ω, f N ω ^ 2 ∂P N) ^ (1 / 2 : ℝ))) atTop
        (𝓝 (ENNReal.ofReal ((0 : ℝ) ^ (1 / 2 : ℝ)))) := h1.tendsto.comp h
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), ENNReal.ofReal_zero] at h2
    exact h2
  refine h0.congr' ?_
  filter_upwards [hmeas, hint] with N hm hN
  rw [(memLp_two_iff_integrable_sq hm).2 hN |>.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp

end IntermittentField.Corollaries.LLN
