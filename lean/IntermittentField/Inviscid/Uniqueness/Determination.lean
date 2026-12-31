module

public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import IntermittentField.Inviscid.Uniqueness.Variation
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # A finite-dimensional vector measure is determined by its integrals of bounded continuous
functions

On a metric space with its Borel `σ`-algebra, two vector measures with values in a
finite-dimensional normed space which have the same integral against every bounded continuous
real function are equal: the indicator of a measurable set is approximated in `L¹` of the total
variation (a finite measure) by bounded continuous functions.
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace IntermittentField

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem ivuniq_ext (ν ν' : VectorMeasure X F)
    (h : ∀ g : X →ᵇ ℝ, ∫ᵛ x, g x ∂•ν = ∫ᵛ x, g x ∂•ν') : ν = ν' := by
  have hfin := ivuniq_isFiniteMeasure_variation (ν - ν')
  have h0 (g : X →ᵇ ℝ) : ∫ᵛ x, g x ∂•(ν - ν') = 0 := by
    have := ivuniq_isFiniteMeasure_variation ν
    have := ivuniq_isFiniteMeasure_variation ν'
    rw [VectorMeasure.integral_sub_vectorMeasure (g.integrable _) (g.integrable _), h g, sub_self]
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  rw [← sub_eq_zero]
  refine VectorMeasure.ext fun E hE ↦ ?_
  have hint : MemLp (E.indicator fun _ ↦ (1 : ℝ)) 1 (ν - ν').variation :=
    memLp_indicator_const 1 hE 1 (Or.inr (measure_ne_top _ _))
  rw [FunLike.coe_zero, Pi.zero_apply]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨g, hg, -⟩ := hint.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ENNReal.ofReal_pos.2 hε).ne'
  have h1 := VectorMeasure.integral_indicator_const (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := ν - ν') (1 : ℝ) hE
  have h2 := VectorMeasure.integral_sub (μ := ν - ν') (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (f := E.indicator fun _ ↦ (1 : ℝ)) (g := g) (memLp_one_iff_integrable.1 hint)
    (g.integrable _)
  have h3 := VectorMeasure.enorm_integral_le_lintegral_enorm (μ := ν - ν')
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := (E.indicator fun _ ↦ (1 : ℝ)) - (g : X → ℝ))
  rw [h2, h0 g, sub_zero, h1, ContinuousLinearMap.lsmul_apply, one_smul] at h3
  have hB : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := F)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact ContinuousLinearMap.opNorm_lsmul_le
  rw [← eLpNorm_one_eq_lintegral_enorm (hint.aestronglyMeasurable.sub
    g.continuous.aestronglyMeasurable)] at h3
  have h4 := h3.trans ((mul_le_mul' hB hg).trans_eq (one_mul _))
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h4
  linarith

end IntermittentField
