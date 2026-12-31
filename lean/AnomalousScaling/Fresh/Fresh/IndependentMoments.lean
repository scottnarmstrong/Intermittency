module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Second moments of independent shells

The cross moments of a centered sum come from pairs of observations of
the same shell.
-/

public section

open MeasureTheory ProbabilityTheory

namespace AnomalousScaling.Fresh

/-- Two scalar observations of independent shells have no cross-shell
contribution to the product expectation if each observation is centered. -/
theorem integral_sum_mul_sum_of_indepFun
    {Ω β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    {X : ι → Ω → β} (hind : iIndepFun X μ) {f g : β → ℝ}
    (hf : Measurable f) (hg : Measurable g) (s : Finset ι)
    (hf₂ : ∀ i ∈ s, MemLp (f ∘ X i) 2 μ) (hg₂ : ∀ i ∈ s, MemLp (g ∘ X i) 2 μ)
    (hf₀ : ∀ i ∈ s, ∫ ω, f (X i ω) ∂μ = 0) :
    (∫ ω, (∑ i ∈ s, f (X i ω)) * (∑ j ∈ s, g (X j ω)) ∂μ) =
      ∑ i ∈ s, ∫ ω, f (X i ω) * g (X i ω) ∂μ := by
  classical
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (fun ω ↦ f (X i ω) * g (X j ω)) μ := (hf₂ i hi).integrable_mul (hg₂ j hj)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hint i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s fun j hj ↦ hint i hi j hj]
  apply Finset.sum_eq_single_of_mem i hi
  intro j hj hji
  have hfg := (hind.indepFun hji.symm).comp hf hg
  have h := hfg.integral_mul_eq_mul_integral (hf₂ i hi).aestronglyMeasurable
    (hg₂ j hj).aestronglyMeasurable
  simpa only [Pi.mul_apply, Function.comp_apply, hf₀ i hi, zero_mul] using h

end AnomalousScaling.Fresh
