module

public import SpontaneousStochasticity.Brown.ClockKernel
import MarkovProcess.Killed.Resolvent

/-!
# Resolvent powers on path space

Mix the killed transition kernels by the independent clock sum and read
the result on the product of the time law and the original path law.
-/

public section

namespace SpontaneousStochasticity.Brown

open MarkovProcess MarkovProcess.SubMarkovKernelSemigroup MeasureTheory Set
open scoped ENNReal NNReal

local instance (rate : Set.Ioi (0 : ℝ)) : IsProbabilityMeasure (exponentialClock rate) :=
  exponentialClock_isProbabilityMeasure rate

local instance (rate : Set.Ioi (0 : ℝ)) (k : ℕ) :
    IsProbabilityMeasure (exponentialClockSum rate k) :=
  exponentialClockSum_isProbabilityMeasure rate k

private theorem clockMixture_eq_scaled_potential {α : Type*} [MeasurableSpace α]
    (P : SubMarkovKernelSemigroup α) (rate : Set.Ioi (0 : ℝ)) (x : α) :
    clockMixture P (exponentialClock rate) x =
      ENNReal.ofReal rate.1 • P.resolventPotential rate.1 x := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_clockMixture P _ x hf, lintegral_smul_measure, smul_eq_mul,
    P.lintegral_resolventPotential _ hf]
  have hm : Measurable (fun t => ∫⁻ y, f y ∂P t x) :=
    (Measure.measurable_lintegral hf).comp
      (P.measurable_toMeasure.comp (measurable_id.prodMk measurable_const))
  exact lintegral_exponentialClock rate hm

variable {α : Type*} [MetricSpace α] [CompleteSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] [LocallyCompactSpace α] [Nonempty α]
  {P : SubMarkovKernelSemigroup α}

private theorem map_clockMixture_killedSemigroup
    (hP : P.IsConservative) (hF : P.IsFellerKernelSemigroup) (hK : P.KolmogorovRegular hP)
    (Q : Set α) (hQ : IsOpen Q) (ρ : Measure NNReal) [IsProbabilityMeasure ρ] (x : Q) :
    let K := IsConservative.killedSemigroup P hP Q hQ hF hK
    let X (p : NNReal × ContinuousPath α) := p.2 p.1
    let S := {p : NNReal × ContinuousPath α | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2}
    (clockMixture K ρ x).map Subtype.val =
      ((ρ.prod (IsConservative.continuousProcess P hP x)).restrict S).map X := by
  intro K X S
  have hX : Measurable X := (ContinuousEval.continuous_eval.comp continuous_swap).measurable
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_coe_nnreal_ennreal.comp measurable_fst)
    ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_snd)
  apply Measure.ext_of_lintegral
  intro f hf
  have hfc : Measurable (fun y : Q => f y.1) := hf.comp measurable_subtype_coe
  rw [lintegral_map hf measurable_subtype_coe, lintegral_clockMixture K ρ x hfc,
    lintegral_map hf hX, ← lintegral_indicator hS]
  have hProd : Measurable (S.indicator (fun p => f (X p))) := (hf.comp hX).indicator hS
  rw [lintegral_prod _ hProd.aemeasurable]
  apply lintegral_congr
  intro t
  change (∫⁻ y : Q, f y.1 ∂IsConservative.killedKernelOn P hP Q hQ t x) = _
  rw [← lintegral_map hf measurable_subtype_coe,
    IsConservative.map_val_killedKernelOn P hP Q hQ t x,
    IsConservative.lintegral_killedKernel P hP Q hQ t x hf]
  rfl

/-- The `k`-fold normalized killed resolvent equals the expectation at the
sum of the independent rate-`λ` clocks, with strict survival. -/
theorem killed_resolvent_iterate_exponentialClockSum
    (hP : P.IsConservative) (hF : P.IsFellerKernelSemigroup) (hK : P.KolmogorovRegular hP)
    (Q : Set α) (hQ : IsOpen Q) (rate : Set.Ioi (0 : ℝ)) (k : ℕ) (x : Q)
    {f : α → ℝ} (hf : Measurable f) (hBound : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) :
    let K := IsConservative.killedSemigroup P hP Q hQ hF hK
    (fun (g : Q → ℝ) y => rate.1 * ∫ z, g z ∂K.resolventPotential rate.1 y)^[k]
        (fun y : Q => f y.1) x =
      ∫ p : NNReal × ContinuousPath α,
        {p : NNReal × ContinuousPath α | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2}.indicator
          (fun p => f (p.2 p.1)) p ∂(exponentialClockSum rate k).prod
            (IsConservative.continuousProcess P hP x) := by
  intro K
  have hOne : (fun (g : Q → ℝ) y => rate.1 * ∫ z, g z ∂K.resolventPotential rate.1 y) =
      fun g y => ∫ z, g z ∂clockMixture K (exponentialClock rate) y := by
    funext g y
    rw [clockMixture_eq_scaled_potential, integral_smul_measure, ENNReal.toReal_ofReal rate.property.le,
      smul_eq_mul]
  obtain ⟨C, hC⟩ := hBound
  have hfc : Measurable (fun y : Q => f y.1) := hf.comp measurable_subtype_coe
  rw [hOne, integral_clockMixture_exponentialClockSum K rate hfc
    ⟨C, fun z => hC z.1⟩, ← integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    map_clockMixture_killedSemigroup hP hF hK Q hQ]
  have hX : Measurable (fun p : NNReal × ContinuousPath α => p.2 p.1) :=
    (ContinuousEval.continuous_eval.comp continuous_swap).measurable
  have hS : MeasurableSet
      {p : NNReal × ContinuousPath α | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
      ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_snd)
  rw [integral_map hX.aemeasurable hf.aestronglyMeasurable, integral_indicator hS]

end SpontaneousStochasticity.Brown
