module

import QuenchedIntermittency.Provider.analytic_zero_set_gaussian_eq_zero
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-! # `analytic_zero_set_gaussian_eq_zero`

Source: *Quenched intermittency*, `sections/07-flat.tex:89-91`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Matrix
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

/-- Lemma 9.4: zeros of an analytic function that is nonzero at a point of the Gaussian support. -/
theorem analytic_zero_set_gaussian_eq_zero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (f : E → ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (hne : ∃ b ∈ μ.support, f b ≠ 0) :
    μ {x | f x = 0} = 0 :=
  by exact QuenchedIntermittency.Provider.analytic_zero_set_gaussian_eq_zero E μ hμ f hf hne

end

end QuenchedIntermittency
