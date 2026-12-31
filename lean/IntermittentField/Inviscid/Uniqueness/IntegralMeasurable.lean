module

public import IntermittentField.Inviscid.Uniqueness.Approximation
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Measurability of the integral of a continuous function against a random vector measure

If `ω ↦ ν ω E` is measurable for every measurable set `E` and the `ν ω` are supported on a compact
set `K`, then `ω ↦ ∫ f d(ν ω)` is measurable for every continuous `f`: simple functions first (by
induction), then dominated convergence.
-/

public section

open MeasureTheory Filter Topology

namespace IntermittentField

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {Ω : Type*} [MeasurableSpace Ω]

omit [MetricSpace X] [BorelSpace X] in
private theorem ivuniq_measurable_integral_simple {ν : Ω → VectorMeasure X F}
    (hmeas : ∀ E, MeasurableSet E → Measurable fun ω ↦ ν ω E) (s : SimpleFunc X ℝ) :
    Measurable fun ω ↦ ∫ᵛ x, s x ∂•ν ω := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  induction s using SimpleFunc.induction with
  | @const c s hs =>
    have e : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)) =
        s.indicator fun _ ↦ c := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx, SimpleFunc.piecewise_apply]
    simp only [e]
    have h (ω) : ∫ᵛ x, s.indicator (fun _ ↦ c) x ∂•ν ω = c • ν ω s := by
      have := ivuniq_isFiniteMeasure_variation (ν ω)
      rw [VectorMeasure.integral_indicator_const _ hs]
      simp
    simp only [h]
    exact (hmeas s hs).const_smul c
  | @add f g hdisj hf hg =>
    have h (ω) : ∫ᵛ x, (f + g) x ∂•ν ω = ∫ᵛ x, f x ∂•ν ω + ∫ᵛ x, g x ∂•ν ω := by
      have := ivuniq_isFiniteMeasure_variation (ν ω)
      simp only [SimpleFunc.coe_add, Pi.add_apply]
      exact VectorMeasure.integral_fun_add (SimpleFunc.integrable_of_isFiniteMeasure _)
        (SimpleFunc.integrable_of_isFiniteMeasure _)
    simp only [h]
    exact hf.add hg

/-- The integral of a continuous function against a random vector measure supported on a compact
set is measurable. -/
theorem ivuniq_measurable_integral {K : Set X} (hK : IsCompact K) {ν : Ω → VectorMeasure X F}
    (hmeas : ∀ E, MeasurableSet E → Measurable fun ω ↦ ν ω E)
    (hsupp : ∀ ω E, MeasurableSet E → ν ω E = ν ω (E ∩ K)) {f : X → ℝ} (hf : Continuous f) :
    Measurable fun ω ↦ ∫ᵛ x, f x ∂•ν ω := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine measurable_of_tendsto_metrizable
    (fun n ↦ ivuniq_measurable_integral_simple hmeas
      (SimpleFunc.approxOn f hf.measurable Set.univ 0 (Set.mem_univ 0) n))
    (tendsto_pi_nhds.2 fun ω ↦ ?_)
  have := ivuniq_isFiniteMeasure_variation (ν ω)
  exact VectorMeasure.tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ + ‖f x‖)
    (fun n ↦ SimpleFunc.aestronglyMeasurable _)
    ((ivuniq_integrable hK (hsupp ω) hf).norm.add (ivuniq_integrable hK (hsupp ω) hf).norm)
    (fun n ↦ Eventually.of_forall fun x ↦
      SimpleFunc.norm_approxOn_zero_le hf.measurable (Set.mem_univ 0) x n)
    (Eventually.of_forall fun x ↦
      SimpleFunc.tendsto_approxOn hf.measurable (Set.mem_univ 0) (subset_closure (Set.mem_univ _)))

end IntermittentField
