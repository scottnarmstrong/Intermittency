module

public import SpontaneousStochasticity.Gauss.Clock
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # Mean and variance of the random observation time -/

public section

namespace SpontaneousStochasticity.Gauss

open Brown Filter MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private theorem gaussian_clock_mgf (rate : Set.Ioi (0 : ℝ)) (k : ℕ) {a : ℝ}
    (ha : a < rate.1) :
    mgf (fun s : ℝ≥0 => (s : ℝ)) (exponentialClockSum rate k) a =
      rate.1 ^ k * (rate.1 - a) ^ (-(k : ℤ)) := by
  let f (s : ℝ≥0) := Real.exp (a * (s : ℝ))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  unfold mgf
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
      hf.aestronglyMeasurable, gaussian_clock_exponential_moment rate a ha,
    ENNReal.toReal_ofReal (pow_nonneg (div_nonneg rate.property.le (sub_pos.mpr ha).le) k),
    div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]

private theorem gaussian_clock_integrableExpSet (rate : Set.Ioi (0 : ℝ)) (k : ℕ) :
    Iio rate.1 ⊆ interior (integrableExpSet (fun s : ℝ≥0 => (s : ℝ))
      (exponentialClockSum rate k)) := by
  apply interior_maximal _ isOpen_Iio
  intro a ha
  have hm : Measurable (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (a * (s : ℝ)))) := by fun_prop
  have hfin : (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (a * (s : ℝ)))
      ∂exponentialClockSum rate k) ≠ ⊤ := by
    rw [gaussian_clock_exponential_moment rate a ha k]
    exact ENNReal.ofReal_ne_top
  unfold integrableExpSet
  simpa only [mem_ofPred_eq, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin

private theorem gaussian_clock_derivative {lam a : ℝ} (ha : a < lam) (c : ℝ) (k : ℕ) :
    HasDerivAt (fun u => c * (lam - u) ^ (-(k : ℤ)))
      (c * (k : ℝ) * (lam - a) ^ (-((k + 1 : ℕ) : ℤ))) a := by
  have hbase : HasDerivAt (fun u : ℝ => lam - u) (-1) a := by
    convert (hasDerivAt_const a lam).sub (hasDerivAt_id a) using 1
    · rfl
    · exact (zero_sub (1 : ℝ)).symm
  have hp := ((hasDerivAt_zpow (-(k : ℤ)) (lam - a)
    (Or.inl (sub_pos.mpr ha).ne')).comp a hbase).const_mul c
  convert hp using 1
  · rfl
  · push_cast
    rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by omega]
    ring

private theorem gaussian_clock_deriv_mgf (rate : Set.Ioi (0 : ℝ)) (k : ℕ) {a : ℝ}
    (ha : a < rate.1) :
    deriv (mgf (fun s : ℝ≥0 => (s : ℝ)) (exponentialClockSum rate k)) a =
      (rate.1 ^ k * (k : ℝ)) * (rate.1 - a) ^ (-((k + 1 : ℕ) : ℤ)) := by
  apply HasDerivAt.deriv
  apply (gaussian_clock_derivative ha (rate.1 ^ k) k).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ha] with u hu
  exact gaussian_clock_mgf rate k hu

/-- The first two raw moments of the clock sum, with integrability of both. -/
theorem gaussian_clock_raw_moments (rate : Set.Ioi (0 : ℝ)) (k : ℕ) :
    let mu := exponentialClockSum rate k
    Integrable (fun s : ℝ≥0 => (s : ℝ)) mu ∧ Integrable (fun s : ℝ≥0 => (s : ℝ) ^ 2) mu ∧
      (∫ s : ℝ≥0, (s : ℝ) ∂mu) = (k : ℝ) / rate.1 ∧
      (∫ s : ℝ≥0, (s : ℝ) ^ 2 ∂mu) = (k : ℝ) * ((k : ℝ) + 1) / rate.1 ^ 2 := by
  intro mu
  let lam := rate.1
  have h0 := gaussian_clock_integrableExpSet rate k (show 0 ∈ Iio lam from rate.property)
  refine ⟨?_, integrable_pow_of_mem_interior_integrableExpSet h0 2, ?_, ?_⟩
  · simpa only [pow_one] using integrable_pow_of_mem_interior_integrableExpSet h0 1
  · rw [← deriv_mgf_zero h0, gaussian_clock_deriv_mgf rate k rate.property]
    rw [sub_zero, zpow_neg, zpow_natCast, pow_succ]
    field_simp [rate.property.ne']
  · have hSecond :
        deriv (deriv (mgf (fun s : ℝ≥0 => (s : ℝ)) mu)) 0 =
          (lam ^ k * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) * lam ^ (-((k + 1 + 1 : ℕ) : ℤ)) := by
      have h := gaussian_clock_derivative (show 0 < lam from rate.property)
        (lam ^ k * (k : ℝ)) (k + 1)
      rw [sub_zero] at h
      refine (h.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Iio_mem_nhds rate.property] with u hu using gaussian_clock_deriv_mgf rate k hu
    change (∫ s : ℝ≥0, ((fun u : ℝ≥0 => (u : ℝ)) ^ 2) s ∂exponentialClockSum rate k) = _
    rw [← iteratedDeriv_mgf_zero h0 2, show 2 = 1 + 1 by decide, iteratedDeriv_succ,
      iteratedDeriv_one, hSecond, zpow_neg, zpow_natCast, pow_succ lam (k + 1), pow_succ lam k]
    push_cast
    change lam ^ k * (k : ℝ) * ((k : ℝ) + 1) * (lam ^ k * lam * lam)⁻¹ =
      (k : ℝ) * ((k : ℝ) + 1) / lam ^ 2
    field_simp [show lam ≠ 0 from rate.property.ne']

end SpontaneousStochasticity.Gauss
