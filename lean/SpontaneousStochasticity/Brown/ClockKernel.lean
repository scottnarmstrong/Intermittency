module

public import SpontaneousStochasticity.Brown.Clock
public import MarkovProcess.Killed.Semigroup
import MarkovProcess.Killed.Resolvent
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Killed laws at exponential clocks

The kernel at the sum of independent clocks is the composed one-clock
kernel. Its ambient pushforward is the joint time–path law restricted to
strict survival, so the same identity applies to signed bounded tests.
-/

public section

namespace SpontaneousStochasticity.Brown

open MarkovProcess MarkovProcess.SubMarkovKernelSemigroup MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α]

local instance (rate : Set.Ioi (0 : ℝ)) : IsProbabilityMeasure (exponentialClock rate) :=
  exponentialClock_isProbabilityMeasure rate

local instance (rate : Set.Ioi (0 : ℝ)) (k : ℕ) :
    IsProbabilityMeasure (exponentialClockSum rate k) :=
  exponentialClockSum_isProbabilityMeasure rate k

/-- Mix the transition measures of a semigroup by an independent time law. -/
@[expose] noncomputable def clockMixture (P : SubMarkovKernelSemigroup α)
    (ρ : Measure NNReal) [SFinite ρ] : Kernel α α where
  toFun x := ρ.bind (fun t => P t x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hm : Measurable (fun p : α × NNReal => P p.2 p.1 s) :=
      (P.measurable_measure hs).comp measurable_swap
    have h x : (ρ.bind (fun t => P t x)) s = ∫⁻ t, P t x s ∂ρ :=
      Measure.bind_apply hs (P.measurable_toMeasure.comp (measurable_id.prodMk measurable_const)).aemeasurable
    simp_rw [h]
    exact hm.lintegral_prod_right'

theorem lintegral_clockMixture (P : SubMarkovKernelSemigroup α)
    (ρ : Measure NNReal) [SFinite ρ] (x : α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂clockMixture P ρ x = ∫⁻ t, ∫⁻ y, f y ∂P t x ∂ρ :=
  Measure.lintegral_bind
    (P.measurable_toMeasure.comp (measurable_id.prodMk measurable_const)).aemeasurable hf.aemeasurable

theorem clockMixture_subMarkov (P : SubMarkovKernelSemigroup α)
    (ρ : Measure NNReal) [IsProbabilityMeasure ρ] :
    IsSubMarkovKernel (clockMixture P ρ) := by
  intro x
  rw [← lintegral_one, lintegral_clockMixture P ρ x measurable_const]
  simp only [lintegral_one]
  exact (lintegral_mono fun t => P.measure_univ_le_one t x).trans_eq (by simp)

/-- The clock mixture at the successor number of clocks is a one-clock step
followed by the remaining independent clocks. -/
theorem clockMixture_exponentialClockSum_succ (P : SubMarkovKernelSemigroup α)
    (rate : Set.Ioi (0 : ℝ)) (k : ℕ) :
    clockMixture P (exponentialClockSum rate (k + 1)) =
      (clockMixture P (exponentialClockSum rate k)).comp (clockMixture P (exponentialClock rate)) := by
  let : IsFiniteKernel (clockMixture P (exponentialClock rate)) :=
    (clockMixture_subMarkov P (exponentialClock rate)).isFiniteKernel
  let : IsFiniteKernel (clockMixture P (exponentialClockSum rate k)) :=
    (clockMixture_subMarkov P (exponentialClockSum rate k)).isFiniteKernel
  apply Kernel.ext
  intro x
  apply Measure.ext
  intro U hU
  let f : α → ℝ≥0∞ := U.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hU
  suffices he :
      ∫⁻ y, f y ∂clockMixture P (exponentialClockSum rate (k + 1)) x =
        ∫⁻ y, f y ∂((clockMixture P (exponentialClockSum rate k)).comp
          (clockMixture P (exponentialClock rate))) x by
    simpa only [f, lintegral_indicator hU, lintegral_one, Measure.restrict_apply_univ] using he
  let R (g : α → ℝ≥0∞) (y : α) := ENNReal.ofReal rate.1 * P.kernelResolvent rate.1 g y
  have hiter (n : ℕ) (y : α) :
      ∫⁻ z, f z ∂clockMixture P (exponentialClockSum rate n) y = R^[n] f y :=
    (lintegral_clockMixture P _ y hf).trans
      (kernelResolvent_iterate_exponentialClockSum P rate hf n y).symm
  have hMeas : Measurable (R^[k] f) := by
    have hEq : R^[k] f = fun y => ∫⁻ z, f z ∂clockMixture P (exponentialClockSum rate k) y :=
      funext fun y => (hiter k y).symm
    rw [hEq]
    exact (Measure.measurable_lintegral hf).comp (clockMixture P _).measurable
  rw [hiter, Function.iterate_succ_apply', Kernel.lintegral_comp _ _ _ hf]
  simp_rw [hiter]
  rw [lintegral_clockMixture P _ x hMeas]
  exact (lintegral_exponentialClock rate ((Measure.measurable_lintegral hMeas).comp
    (P.measurable_toMeasure.comp (measurable_id.prodMk measurable_const)))).symm

/-- Composing the one-clock integral gives the signed test integral against
the mixture at the sum of the clocks. -/
theorem integral_clockMixture_exponentialClockSum (P : SubMarkovKernelSemigroup α)
    (rate : Set.Ioi (0 : ℝ)) {f : α → ℝ} (hf : Measurable f)
    (hBound : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) (k : ℕ) (x : α) :
    (fun g y => ∫ z, g z ∂clockMixture P (exponentialClock rate) y)^[k] f x =
      ∫ y, f y ∂clockMixture P (exponentialClockSum rate k) x := by
  let : IsFiniteKernel (clockMixture P (exponentialClock rate)) :=
    (clockMixture_subMarkov P (exponentialClock rate)).isFiniteKernel
  induction k generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply]
    have h0 : clockMixture P (exponentialClockSum rate 0) x = Measure.dirac x := by
      change (exponentialClockSum rate 0).bind (fun t => P t x) = _
      have hm : Measurable (fun t => P t x) :=
        P.measurable_toMeasure.comp (measurable_id.prodMk measurable_const)
      rw [exponentialClockSum, Measure.dirac_bind hm, P.zero, Kernel.id_apply]
    rw [h0, integral_dirac' f x hf.stronglyMeasurable]
  | succ k ih =>
    let hK := clockMixture_subMarkov P (exponentialClockSum rate k)
    let : IsFiniteKernel (clockMixture P (exponentialClockSum rate k)) := hK.isFiniteKernel
    rw [Function.iterate_succ_apply', clockMixture_exponentialClockSum_succ]
    have hC := hK.comp (clockMixture_subMarkov P (exponentialClock rate))
    let : IsFiniteMeasure
        (((clockMixture P (exponentialClockSum rate k)).comp (clockMixture P (exponentialClock rate))) x) :=
      ⟨(hC.measure_le_one x univ).trans_lt ENNReal.one_lt_top⟩
    obtain ⟨C, hC⟩ := hBound
    rw [Kernel.integral_comp (Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC))]
    simp_rw [ih]

end SpontaneousStochasticity.Brown
