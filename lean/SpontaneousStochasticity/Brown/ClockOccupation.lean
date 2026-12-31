module

public import SpontaneousStochasticity.Brown.ClockPath
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# One independent clock and real path occupation

Fubini converts the signed observation at an independent exponential
clock into the real discounted occupation integral along the path.
-/

public section

namespace SpontaneousStochasticity.Brown

open MarkovProcess MeasureTheory Set Filter Viscous
open scoped ENNReal NNReal

theorem exponentialClockSum_one (rate : Set.Ioi (0 : ℝ)) :
    exponentialClockSum rate 1 = exponentialClock rate := by
  let := exponentialClock_isProbabilityMeasure rate
  have hadd : Measurable (fun p : NNReal × NNReal => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hpair : Measurable (fun x : NNReal => (x, (0 : NNReal))) :=
    measurable_id.prodMk measurable_const
  rw [exponentialClockSum, exponentialClockSum, Measure.prod_dirac, Measure.map_map hadd hpair]
  simp only [Function.comp_def, add_zero]
  exact Measure.map_id

/-- At one independent exponential time the killed observation integrates to
the rate times the discounted path occupation, also for signed data. -/
theorem integral_exponentialClock_occupation {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (Q : Set E) (hQ : IsOpen Q) (rate : Set.Ioi (0 : ℝ)) (mu : Measure (ContinuousPath E))
    [IsFiniteMeasure mu] {F : E → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C) :
    (∫ p : NNReal × ContinuousPath E,
        {p : NNReal × ContinuousPath E | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2}.indicator
          (fun p => F (p.2 p.1)) p ∂(exponentialClock rate).prod mu) =
      rate.1 * ∫ p, occupationIntegral Q rate.1 F p ∂mu := by
  let S := {p : NNReal × ContinuousPath E | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2}
  let g := S.indicator (fun p => F (p.2 p.1))
  have hs : MeasurableSet S := measurableSet_lt
    (measurable_coe_nnreal_ennreal.comp measurable_fst)
    ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_snd)
  have he : Measurable (fun p : NNReal × ContinuousPath E => p.2 p.1) :=
    (ContinuousEval.continuous_eval.comp continuous_swap).measurable
  have hg : Measurable g := (hF.comp he).indicator hs
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  let := exponentialClock_isProbabilityMeasure rate
  have hi : Integrable g ((exponentialClock rate).prod mu) :=
    Integrable.of_bound hg.aestronglyMeasurable (max C 0) (Eventually.of_forall fun p => by
      by_cases hp : p ∈ S
      · change ‖S.indicator (fun p => F (p.2 p.1)) p‖ ≤ _
        rw [indicator_of_mem hp]
        exact (hC _).trans (le_max_left _ _)
      · rw [show g p = 0 from indicator_of_notMem hp (fun p => F (p.2 p.1)), norm_zero]
        exact hC0)
  rw [integral_prod_symm g hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  let A := {t : ℝ | (ENNReal.ofReal t : ℝ≥0∞) < ContinuousPath.exitTime Q p}
  have hA : MeasurableSet A := measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have hp : Measurable (fun t => g (t, p)) := hg.comp (measurable_id.prodMk measurable_const)
  rw [exponentialClock, integral_map measurable_real_toNNReal.aemeasurable hp.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal rate.property.le, smul_eq_mul, laplaceWeight,
    integral_withDensity_eq_integral_toReal_smul (measurable_laplaceDensity rate.1)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  have hSet : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q p} = A ∩ Ici 0 := by
    ext t
    exact and_comm
  rw [occupationIntegral, hSet, ← Measure.restrict_restrict hA, ← restrict_Ioi_eq_restrict_Ici,
    ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with t
  change (ENNReal.ofReal (Real.exp (-rate.1 * t))).toReal • g (Real.toNNReal t, p) =
    A.indicator (fun s => Real.exp (-rate.1 * s) * F (p (Real.toNNReal s))) t
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  by_cases ht : t ∈ A
  · have hst : (Real.toNNReal t, p) ∈ S := ht
    rw [indicator_of_mem ht, show g (Real.toNNReal t, p) = F (p (Real.toNNReal t)) from
      indicator_of_mem hst _]
  · have hst : (Real.toNNReal t, p) ∉ S := ht
    rw [indicator_of_notMem ht, show g (Real.toNNReal t, p) = 0 from indicator_of_notMem hst _,
      mul_zero]

end SpontaneousStochasticity.Brown
