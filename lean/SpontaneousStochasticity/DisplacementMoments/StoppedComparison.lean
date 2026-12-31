module

public import SpontaneousStochasticity.Viscous.Stopped.Dirichlet
public import MarkovProcess.Path.ExitTime
import SpontaneousStochasticity.Viscous.Stopped.StoppedEvaluation
import Algsuperdiff.Section5.Provider.HomogenizationCorrectorPointwise
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # Reading a Dirichlet comparison at the viscous stopped endpoint -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open DivergenceFormProcess.Form DivergenceFormProcess.StoppedDirichlet
open Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal

/-- A uniform Dirichlet error at a smooth trace costs twice that error in
the stopped expectation started at the center. The time in the constant
forcing term is the actual truncated exit time. -/
theorem viscous_stopped_expectation_of_uniform_dirichlet_error
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} {hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
    {ω : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}} {F : Vec d → PathLaw d}
    (hF : IsViscousPathFamily hg ω nu F)
    {r : ℝ} (hr : 0 < r) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ0 : ψ 0 = 0) {a B : ℝ} (hB : 0 ≤ B)
    (u : H1Function (openCube (0 : Vec d) r))
    (htrace : MemH10 (openCube (0 : Vec d) r) (fun x => u.toFun x - ψ x))
    (hu : IsScalarForcedWeakSolution
      (fun x => nu.1 • (1 : Mat d) + anchoredStream hg ω x)
      (openCube (0 : Vec d) r) (fun _ => a) u)
    (hnear : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) r), |u.toFun x - ψ x| ≤ B)
    (t : NNReal) :
    let T := ContinuousPath.exitTimeTrunc (openCube (0 : Vec d) r) t
    |(∫ w, ψ (w (T w)) ∂(F 0).toMeasure) +
      a * (∫ w, (T w : ℝ) ∂(F 0).toMeasure)| ≤ 2 * B := by
  intro T
  let Q := openCube (0 : Vec d) r
  let f : Q →ᵇ ℝ := BoundedContinuousFunction.const Q a
  let μ := (F 0).toMeasure
  have hQ := Viscous.viscousCube_domain (0 : Vec d) r
  have h0 : (0 : Vec d) ∈ Q := by
    intro i _
    have h : 0 < r / 2 := by positivity
    simpa only [mem_Ioo, Pi.zero_apply, zero_sub, zero_add, neg_lt_zero] using And.intro h h
  have : NeZero d := ⟨by omega⟩
  have hu' :
      IsScalarForcedWeakSolution (Viscous.viscousAnalyticData hg ω nu hd).a
        Q (Viscous.extendCubeDatum Q f) u := by
    exact hu.congr_datum (by
      filter_upwards [ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with x hx
      rw [Viscous.extendCubeDatum_apply, dite_eq_left hx]
      rfl)
  obtain ⟨v, hvTrace, hvEq, hvStop⟩ :=
    Viscous.viscous_stopped_dirichlet hd hF 0 hr f ψ hψ u htrace hu'
  have hvB : ∀ x, |v x - ψ x| ≤ B := by
    have hOn : ∀ x ∈ Q, |v x - ψ x| ≤ B := by
      apply Algsuperdiff.Section5.Support.le_of_ae_le_of_continuousOn hQ.isOpen
      · filter_upwards [hvEq, hnear] with x hx hxb
        rw [← hx]
        exact hxb
      · exact continuous_abs.comp_continuousOn (v.continuous.sub hψ.continuous).continuousOn
      · exact continuousOn_const
    intro x
    by_cases hx : x ∈ Q
    · exact hOn x hx
    · rw [hvTrace x hx, sub_self, abs_zero]
      exact hB
  have htime (w : ContinuousPath (Vec d)) : Viscous.cubeStoppedIntegral Q t f w = a * (T w : ℝ) := by
    rw [Viscous.cubeStoppedIntegral_eq_interval_of_eqOn t f (G := fun _ => a) (fun _ _ => rfl) w,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hDyn := hvStop t 0 h0
  change (∫ w, v (w (T w)) ∂μ) = v 0 - ∫ w, Viscous.cubeStoppedIntegral Q t f w ∂μ at hDyn
  simp_rw [htime, integral_const_mul] at hDyn
  obtain ⟨_, hMarkov⟩ := hF.1
  have hC : IsCompact (closure Q) := hQ.isBoundedDomain.isBounded.isCompact_closure
  have hiV : Integrable (fun w => v (w (T w))) μ :=
    Viscous.integrable_viscous_stopped_eval hMarkov hQ.isOpen hC t h0 v.continuous
  have hiψ : Integrable (fun w => ψ (w (T w))) μ :=
    Viscous.integrable_viscous_stopped_eval hMarkov hQ.isOpen hC t h0 hψ.continuous
  have hdiff : |(∫ w, ψ (w (T w)) ∂μ) - ∫ w, v (w (T w)) ∂μ| ≤ B := by
    rw [← integral_sub hiψ hiV]
    have hn := norm_integral_le_integral_norm (μ := μ) (fun w => ψ (w (T w)) - v (w (T w)))
    simp only [Real.norm_eq_abs] at hn
    refine hn.trans ?_
    have h := integral_mono_ae (hiψ.sub hiV).abs (integrable_const B)
      (Filter.Eventually.of_forall fun w => by
        change |ψ (w (T w)) - v (w (T w))| ≤ B
        rw [abs_sub_comm]
        exact hvB _)
    simpa only [Pi.sub_apply, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul] using h
  have hv0 := hvB 0
  rw [hψ0, sub_zero] at hv0
  calc
    _ = |((∫ w, ψ (w (T w)) ∂μ) - ∫ w, v (w (T w)) ∂μ) + v 0| := by
      rw [hDyn]
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hdiff hv0).trans_eq (by ring))

end SpontaneousStochasticity.DisplacementMoments
