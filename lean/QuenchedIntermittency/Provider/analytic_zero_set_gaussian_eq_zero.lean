module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Basic

import QuenchedIntermittency.Gauss.Null.Null

/-! # Analytic zero sets under Gaussian laws -/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Lemma 9.4: zeros of an analytic function that is nonzero at a point of the Gaussian support. -/
theorem analytic_zero_set_gaussian_eq_zero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (f : E → ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (hne : ∃ b ∈ μ.support, f b ≠ 0) :
    μ {x | f x = 0} = 0 := by
  obtain ⟨b, hb, hfb⟩ := hne
  refine Gauss.qigaussB_null μ hμ f hf.continuous ?_ b hb hfb
  intro x v t _
  exact (hf _ (mem_univ _)).comp
    ((analyticAt_const (v := x)).add (analyticAt_id.smul (analyticAt_const (v := v))))

end

end QuenchedIntermittency.Provider
