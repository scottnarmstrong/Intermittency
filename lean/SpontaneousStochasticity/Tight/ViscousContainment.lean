module

public import SpontaneousStochasticity.Interfaces.Tight
public import SpontaneousStochasticity.Contain.Oscillation
import SpontaneousStochasticity.Contain.DiscountedExit
import SpontaneousStochasticity.Tight.TransformLimit
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Gauge.Covariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MarkovProcess.Path.ExitTimeShift
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # The deterministic containment estimate for the viscous path laws -/

public section

namespace SpontaneousStochasticity.Tight

open Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

private theorem tight_integral_discount_interval {lam t : ℝ} (ht : 0 ≤ t) :
    lam * (∫ s in Ico (0 : ℝ) t, Real.exp (-lam * s)) = 1 - Real.exp (-lam * t) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => Real.exp (-lam * r))
      (-lam * Real.exp (-lam * s)) s := by
    simpa only [mul_comm (Real.exp _), mul_one, id_eq] using
      (((hasDerivAt_id s).const_mul (-lam)).exp)
  have hc : Continuous (fun s : ℝ => -lam * Real.exp (-lam * s)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht, integral_const_mul, mul_zero, Real.exp_zero] at h
  rw [integral_Ico_eq_integral_Ioc]
  linarith only [h, neg_mul lam (∫ s in Ioc (0 : ℝ) t, Real.exp (-lam * s))]

open _root_.Classical in
private theorem tight_viscous_unit_exit_identity {d : ℕ} (P : PathLaw d)
    {Q : Set (Vec d)} (hQ : IsOpen Q) {lam : ℝ} (hlam : 0 < lam)
    (hfin : (∫⁻ w, ContinuousPath.exitTime Q w ∂P.toMeasure) < ⊤) :
    1 - lam * (∫ w, (∫ t in {t : ℝ | 0 ≤ t ∧
        ENNReal.ofReal t < ContinuousPath.exitTime Q w},
        Real.exp (-lam * t) * (if w (Real.toNNReal t) ∈ Q then (1 : ℝ) else 0)) ∂P.toMeasure) =
      ∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
        Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal) ∂P.toMeasure := by
  classical
  let τ := ContinuousPath.exitTime Q
  let f (w) := if τ w = ⊤ then 0 else Real.exp (-lam * (τ w).toReal)
  have hτ : Measurable τ := ContinuousPath.measurable_exitTime Q hQ
  have hf : Measurable f := Measurable.ite (measurableSet_eq_fun hτ measurable_const)
    measurable_const (Real.continuous_exp.measurable.comp (measurable_const.mul hτ.ennreal_toReal))
  have hfi : Integrable f P.toMeasure := (integrable_const (1 : ℝ)).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      dsimp only [f]
      split
      · simp
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hlam.le) ENNReal.toReal_nonneg))
  have hEq : (∫ w, (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ w},
          Real.exp (-lam * t) * (if w (Real.toNNReal t) ∈ Q then (1 : ℝ) else 0)) ∂P.toMeasure) =
      ∫ w, lam⁻¹ * (1 - f w) ∂P.toMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_lt_top hτ hfin.ne] with w hw
    have hset : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ w} = Ico 0 (τ w).toReal := by
      ext t
      constructor
      · rintro ⟨ht, ht'⟩
        exact ⟨ht, by simpa only [ENNReal.toReal_ofReal ht] using (ENNReal.toReal_lt_toReal
          ENNReal.ofReal_ne_top hw.ne).mpr ht'⟩
      · rintro ⟨ht, ht'⟩
        exact ⟨ht, (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hw.ne).mp (by
          rw [ENNReal.toReal_ofReal ht]; exact ht')⟩
    rw [hset]
    have h := tight_integral_discount_interval (lam := lam) (t := (τ w).toReal) ENNReal.toReal_nonneg
    have hin : (∫ t in Ico 0 (τ w).toReal,
          Real.exp (-lam * t) * (if w (Real.toNNReal t) ∈ Q then (1 : ℝ) else 0)) =
        ∫ t in Ico 0 (τ w).toReal, Real.exp (-lam * t) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht
      have hsurv := (show t ∈ {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < τ w} by rwa [hset]).2
      have hmem := ContinuousPath.mem_of_lt_exitTime Q w (Real.toNNReal t) hsurv
      simp only [ite_eq_left hmem, mul_one]
    rw [hin]
    simp only [f, ite_eq_right hw.ne]
    calc
      _ = lam⁻¹ * (lam * ∫ t in Ico (0 : ℝ) (τ w).toReal, Real.exp (-lam * t)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
      _ = _ := congrArg (lam⁻¹ * ·) h
  change 1 - lam * _ = ∫ w, f w ∂P.toMeasure
  rw [hEq, integral_const_mul, integral_sub (integrable_const _) hfi, integral_const,
    probReal_univ, smul_eq_mul, one_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  ring

/-- The deterministic exit estimate for all starts in the inner third of a
cube and any positive viscosity. The dimensional constant precedes the sample
and viscosity. -/
theorem tight_viscous_containment_exit (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
        (negative : Bool) (nu : {r : ℝ // 0 < r}) (z : Vec d) {r lam : ℝ},
        0 < r → 0 < lam → ∀ (t : ℝ≥0) (x : Vec d), x ∈ openCube z (r / 3) →
        let Q := openCube z r
        let A := nu.1 + (Contain.streamOscillation Q (anchoredStream hg j)).toReal
        let sample := if negative then Gauge.negateOmegaReg j else j
        (Viscous.livePathLawFor hd hg sample nu x).toMeasure
          {w | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)} ≤
            ENNReal.ofReal (Real.exp (lam * (t : ℝ)) * C * (A / nu.1) ^ C *
              Real.exp (-(r * Real.sqrt (nu.1 * lam) / (C * A)))) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hdet⟩ := Contain.containment_discounted_exit_of_rep d hd
  refine ⟨C, hC, ?_⟩
  intro gamma hg j negative nu z r lam hr hlam t x hx Q A sample
  let L : Vec d → PathLaw d := Viscous.livePathLawFor hd hg sample nu
  have hL : IsViscousPathFamily hg sample nu L := Viscous.livePathLawFor_isViscousPathFamily ..
  have hQ : IsOpen Q := by
    change IsOpen (openCube z r)
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr]
    exact Metric.isOpen_ball
  have hxQ : x ∈ Q := by
    change x ∈ openCube z r
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z (by positivity),
      Metric.mem_ball] at hx
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr, Metric.mem_ball]
    linarith only [hx, hr]
  have hcoeff (y : Vec d) : anchoredStream hg sample y =
      (if negative then -anchoredStream hg j else anchoredStream hg j) y := by
    cases negative
    · rfl
    · exact Gauge.anchoredStream_negate_omegaReg hg j y
  obtain ⟨u, v, _, hrep, hweak, hoc⟩ := (hL.2 z r hr).2 lam hlam.le (1 : Q →ᵇ ℝ)
  have hweak' : DivergenceFormProcess.Form.IsScalarForcedWeakSolution
      (fun y => nu.1 • (1 : Mat d) + anchoredStream hg sample y) Q
      (fun y => 1 - lam * u.toH1Function.toFun y) u.toH1Function := hweak.congr_datum (by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
    simp only [dite_eq_left hy, BoundedContinuousFunction.coe_one, Pi.one_apply])
  simp only [hcoeff] at hweak'
  have hdet' := hdet hg j nu.2 hlam hr z negative hweak' v hrep x hx
  have hv := hoc x hxQ
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, dite_eq_ite] at hv
  have hId := tight_viscous_unit_exit_identity (L x) hQ hlam ((hL.2 z r hr).1 x hxQ)
  rw [← hv] at hId
  let B := C * (A / nu.1) ^ C * Real.exp (-(r * Real.sqrt (nu.1 * lam) / (C * A)))
  have hA : 0 < A := nu.2.trans_le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hB : 0 < B := mul_pos
    (mul_pos (zero_lt_one.trans_le hC) (Real.rpow_pos_of_pos (div_pos hA nu.2) _)) (Real.exp_pos _)
  have htrans : (∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
        Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal) ∂(L x).toMeasure) ≤
          Real.exp (Real.log B) := by
    rw [Real.exp_log hB, ← hId]
    exact hdet'
  have hprob := tight_measure_early_exit_le (L x) Q hQ hlam.le t (Real.log B) htrans
  rw [Real.exp_add, Real.exp_log hB] at hprob
  simpa only [B, mul_assoc] using hprob

end SpontaneousStochasticity.Tight
