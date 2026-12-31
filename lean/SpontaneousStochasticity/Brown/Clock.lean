module

public import MarkovProcess.Killed.GluingPotential
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exponential clocks for killed transition kernels

The normalized positive-time Laplace weight is a probability law. Products
of that law give independent clocks, and Chapman–Kolmogorov for the killed
kernel gives the resolvent power at their sum.
-/

public section

namespace SpontaneousStochasticity.Brown

open MarkovProcess MeasureTheory ProbabilityTheory Set
open MeasureTheory.Measure (ae_smul_measure)
open scoped ENNReal NNReal

/-- The exponential law at a positive rate, represented on nonnegative times. -/
@[expose] noncomputable def exponentialClock (rate : Set.Ioi (0 : ℝ)) : Measure NNReal :=
  (ENNReal.ofReal rate.1 • laplaceWeight rate.1).map Real.toNNReal

/-- The exponential clock has mass one. -/
theorem exponentialClock_isProbabilityMeasure (rate : Set.Ioi (0 : ℝ)) :
    IsProbabilityMeasure (exponentialClock rate) := by
  constructor
  rw [exponentialClock, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, smul_eq_mul, laplaceWeight_univ rate.property,
    ← ENNReal.ofReal_mul rate.property.le, mul_inv_cancel₀ rate.property.ne', ENNReal.ofReal_one]

/-- Every sample of the exponential clock is positive almost surely. -/
theorem exponentialClock_ae_pos (rate : Set.Ioi (0 : ℝ)) :
    ∀ᵐ t ∂exponentialClock rate, 0 < t := by
  rw [exponentialClock, ae_map_iff measurable_real_toNNReal.aemeasurable
    (measurableSet_Ioi (a := (0 : NNReal)))]
  have h : ∀ᵐ t ∂laplaceWeight rate.1, t ∈ Ioi (0 : ℝ) := by
    unfold laplaceWeight
    exact (ae_withDensity_iff (measurable_laplaceDensity rate.1)).2
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht _ => ht)
  exact (ae_smul_measure h (ENNReal.ofReal rate.1)).mono fun _ ht => Real.toNNReal_pos.mpr ht

/-- The law of the sum of `k` independent clocks, including the empty sum. -/
@[expose] noncomputable def exponentialClockSum (rate : Set.Ioi (0 : ℝ)) :
    ℕ → Measure NNReal
  | 0 => Measure.dirac 0
  | k + 1 => ((exponentialClock rate).prod (exponentialClockSum rate k)).map
      (fun p : NNReal × NNReal => p.1 + p.2)

/-- The sum law has mass one for every number of clocks. -/
theorem exponentialClockSum_isProbabilityMeasure (rate : Set.Ioi (0 : ℝ)) (k : ℕ) :
    IsProbabilityMeasure (exponentialClockSum rate k) := by
  induction k with
  | zero =>
    rw [exponentialClockSum]
    infer_instance
  | succ k ih =>
    let := ih
    let := exponentialClock_isProbabilityMeasure rate
    rw [exponentialClockSum]
    have hAdd : Measurable (fun p : NNReal × NNReal => p.1 + p.2) :=
      measurable_fst.add measurable_snd
    exact (Measure.isProbabilityMeasure_map_iff hAdd.aemeasurable).2 inferInstance

/-- The sum is positive almost surely when there is at least one clock. -/
theorem exponentialClockSum_succ_ae_pos (rate : Set.Ioi (0 : ℝ)) (k : ℕ) :
    ∀ᵐ t ∂exponentialClockSum rate (k + 1), 0 < t := by
  let := exponentialClockSum_isProbabilityMeasure rate k
  have hAdd : Measurable (fun p : NNReal × NNReal => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  rw [exponentialClockSum, ae_map_iff hAdd.aemeasurable
    (measurableSet_Ioi (a := (0 : NNReal)))]
  apply (Measure.ae_prod_iff_ae_ae (hAdd measurableSet_Ioi)).2
  filter_upwards [exponentialClock_ae_pos rate] with s hs
  exact Filter.Eventually.of_forall fun t => hs.trans_le (le_add_of_nonneg_right (zero_le : 0 ≤ t))

/-- The normalized Laplace transform is the one-clock average. -/
theorem lintegral_exponentialClock (rate : Set.Ioi (0 : ℝ)) {g : NNReal → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ t, g t ∂exponentialClock rate =
      ENNReal.ofReal rate.1 * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-rate.1 * t)) * g (Real.toNNReal t) := by
  rw [exponentialClock, lintegral_map hg measurable_real_toNNReal, lintegral_smul_measure,
    smul_eq_mul]
  congr 1
  exact lintegral_laplaceWeight rate.1 (hg.comp measurable_real_toNNReal)

variable {α : Type*} [MeasurableSpace α]

/-- Powers of the normalized kernel resolvent are averages at the sum of
independent exponential clocks. Apply this to the killed semigroup on the
open domain so that the transition measures already enforce strict survival. -/
theorem kernelResolvent_iterate_exponentialClockSum (P : SubMarkovKernelSemigroup α)
    (rate : Set.Ioi (0 : ℝ)) {f : α → ℝ≥0∞} (hf : Measurable f) (k : ℕ) (x : α) :
    (fun g y => ENNReal.ofReal rate.1 * P.kernelResolvent rate.1 g y)^[k] f x =
      ∫⁻ t, ∫⁻ y, f y ∂P t x ∂exponentialClockSum rate k := by
  let R (g : α → ℝ≥0∞) (y : α) := ENNReal.ofReal rate.1 * P.kernelResolvent rate.1 g y
  have hR (g : α → ℝ≥0∞) (hg : Measurable g) (y : α) :
      R g y = ∫⁻ t, ∫⁻ z, g z ∂P t y ∂exponentialClock rate := by
    exact (lintegral_exponentialClock rate
      ((Measure.measurable_lintegral hg).comp
        (P.measurable_toMeasure.comp (measurable_id.prodMk measurable_const)))).symm
  have hm : ∀ y : α, Measurable (fun t => ∫⁻ z, f z ∂P t y) := fun y =>
    (Measure.measurable_lintegral hf).comp
      (P.measurable_toMeasure.comp (measurable_id.prodMk measurable_const))
  change (R^[k] f) x = _
  induction k generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, exponentialClockSum, lintegral_dirac' _ (hm x), P.zero,
      Kernel.id_apply, lintegral_dirac' _ hf]
  | succ k ih =>
    let := exponentialClock_isProbabilityMeasure rate
    let := exponentialClockSum_isProbabilityMeasure rate k
    have hJoint : Measurable (fun p : α × NNReal => ∫⁻ y, f y ∂P p.2 p.1) :=
      ((Measure.measurable_lintegral hf).comp P.measurable_toMeasure).comp measurable_swap
    have hMk : Measurable (R^[k] f) := by
      have he : R^[k] f = fun y => ∫⁻ t, ∫⁻ z, f z ∂P t y ∂exponentialClockSum rate k :=
        funext ih
      rw [he]
      exact hJoint.lintegral_prod_right' (ν := exponentialClockSum rate k)
    have hAdd : Measurable (fun p : NNReal × NNReal => p.1 + p.2) :=
      measurable_fst.add measurable_snd
    rw [Function.iterate_succ_apply', hR _ hMk, exponentialClockSum, lintegral_map (hm x) hAdd]
    have hProd : Measurable (fun p : NNReal × NNReal => ∫⁻ y, f y ∂P (p.1 + p.2) x) :=
      (hm x).comp hAdd
    rw [lintegral_prod _ hProd.aemeasurable]
    apply lintegral_congr fun s => ?_
    have : IsFiniteMeasure (P s x) := ⟨(P.measure_univ_le_one s x).trans_lt ENNReal.one_lt_top⟩
    simp_rw [ih, P.lintegral_add s _ x hf]
    exact lintegral_lintegral_swap hJoint.aemeasurable

end SpontaneousStochasticity.Brown
