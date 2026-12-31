module

public import SpontaneousStochasticity.DisplacementMoments.PathMoments
public import MarkovProcess.Path.ExitTime
import SpontaneousStochasticity.Viscous.Stopped.StoppedEvaluation
import SpontaneousStochasticity.Viscous.Exist.Representative
import Mathlib.MeasureTheory.Function.L2Space

/-! # Removal of stopping on the rare early-exit event -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open DivergenceFormProcess.StoppedDirichlet
open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal

private theorem confinement_remove_rare {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Set Ω} (hB : MeasurableSet B)
    {f g Z : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hZ : MemLp Z 2 μ) (hZ0 : 0 ≤ᵐ[μ] Z) {D U : ℝ} (hD : 0 ≤ D)
    (hfZ : ∀ᵐ w ∂μ, |f w| ≤ D * Z w) (hgU : ∀ᵐ w ∂μ, |g w| ≤ D * U)
    (heq : ∀ w ∉ B, f w = g w) :
    Integrable f μ ∧
      |(∫ w, f w ∂μ) - ∫ w, g w ∂μ| ≤
        D * ((Real.sqrt (∫ w, Z w ^ (2 : ℕ) ∂μ)) * Real.sqrt (μ.real B) + U * μ.real B) := by
  let I := B.indicator (fun _ : Ω => (1 : ℝ))
  have hI0 (w : Ω) : 0 ≤ I w := by
    by_cases hw : w ∈ B <;> simp [I, hw]
  have hI : MemLp I 2 μ := memLp_indicator_const _ hB _ (Or.inr (measure_ne_top μ _))
  have hII : ∀ w, I w ^ (2 : ℕ) = I w := by
    intro w
    by_cases hw : w ∈ B <;> simp [I, hw]
  have hIint : (∫ w, I w ∂μ) = μ.real B := integral_indicator_one hB
  have hiZ : Integrable Z μ := hZ.integrable (by norm_num)
  have hiF : Integrable f μ := (hiZ.const_mul D).mono' hf (by
    simpa only [Real.norm_eq_abs] using hfZ)
  have hcos := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two hZ0 (Filter.Eventually.of_forall hI0)
    (show MemLp Z (ENNReal.ofReal 2) μ by norm_cast)
    (show MemLp I (ENNReal.ofReal 2) μ by norm_cast)
  simp_rw [Real.rpow_two, hII, hIint, ← Real.sqrt_eq_rpow] at hcos
  have hiZI : Integrable (fun w => Z w * I w) μ := by
    have e : (fun w => Z w * I w) = B.indicator Z := by
      funext w
      by_cases hw : w ∈ B <;> simp [I, hw]
    rw [e]
    exact hiZ.indicator hB
  have hiUI := (hI.integrable (by norm_num)).const_mul U
  have hmono : (∫ w, |f w - g w| ∂μ) ≤
      ∫ w, D * (Z w * I w + U * I w) ∂μ := by
    apply integral_mono_ae (hiF.sub hg).abs ((hiZI.add hiUI).const_mul D)
    filter_upwards [hfZ, hgU] with w hwf hwg
    change |f w - g w| ≤ D * (Z w * I w + U * I w)
    by_cases hw : w ∈ B
    · simp only [I, indicator_of_mem hw, mul_one, mul_add]
      exact (abs_sub _ _).trans (add_le_add hwf hwg)
    · simp only [I, indicator_of_notMem hw, heq _ hw, sub_self, abs_zero, mul_zero, add_zero, le_refl]
  refine ⟨hiF, ?_⟩
  rw [← integral_sub hiF hg]
  have habs := norm_integral_le_integral_norm (μ := μ) (fun w => f w - g w)
  rw [Real.norm_eq_abs] at habs
  simp_rw [Real.norm_eq_abs] at habs
  refine (habs.trans hmono).trans ?_
  rw [integral_const_mul, integral_add hiZI hiUI, integral_const_mul, hIint]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hcos _) hD

/-- Removal for any continuous test with polynomial growth, including the
affine and quadratic tests in the transfer proof. -/
theorem confinement_remove_stopping {d : ℕ} (hd : 0 < d)
    {F : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hF : IsStrongMarkovPathFamily F K) {r : ℝ} (hr : 0 < r)
    (t : NNReal) (j : ℕ) {ψ : Vec d → ℝ} (hψ : Continuous ψ)
    {D M gamma : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hg : 0 ≤ gamma) (hg1 : gamma ≤ 1)
    (hψD : ∀ x, |ψ x| ≤ D * euclideanNorm x ^ j)
    (hMom : Integrable (fun w => euclideanNorm (w t) ^ (2 * j)) (F 0).toMeasure)
    (hMomB : (∫ w, euclideanNorm (w t) ^ (2 * j) ∂(F 0).toMeasure) ≤ M ^ (2 : ℕ))
    (hExit : (F 0).toMeasure {w |
        ContinuousPath.exitTime (openCube 0 r) w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (gamma ^ (100 : ℕ))) :
    let V := fun w : ContinuousPath (Vec d) => ψ (w (ContinuousPath.exitTimeTrunc (openCube 0 r) t w))
    Integrable (fun w => ψ (w t)) (F 0).toMeasure ∧
      |(∫ w, ψ (w t) ∂(F 0).toMeasure) - ∫ w, V w ∂(F 0).toMeasure| ≤
        D * (M + (Real.sqrt d * (r / 2)) ^ j) * gamma ^ (50 : ℕ) := by
  intro V
  let μ := (F 0).toMeasure
  let Q := openCube (0 : Vec d) r
  let B := {w : ContinuousPath (Vec d) | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)}
  let Z := fun w : ContinuousPath (Vec d) => euclideanNorm (w t) ^ j
  let U := (Real.sqrt d * (r / 2)) ^ j
  have hQ := Viscous.viscousCube_domain (0 : Vec d) r
  have hB : MeasurableSet B := measurableSet_le
    (ContinuousPath.measurable_exitTime Q hQ.isOpen) measurable_const
  have h0 : (0 : Vec d) ∈ Q := by
    intro i _
    have h : 0 < r / 2 := by positivity
    simpa only [mem_Ioo, Pi.zero_apply, zero_sub, zero_add, neg_lt_zero] using And.intro h h
  have hC : IsCompact (closure Q) := hQ.isBoundedDomain.isBounded.isCompact_closure
  have hV : Integrable V μ := Viscous.integrable_viscous_stopped_eval hF hQ.isOpen hC t h0 hψ
  have hZm : Measurable Z :=
    ((AnnealedMoments.continuous_annealed_displacement (d := d) t).pow j).measurable
  have hZ : MemLp Z 2 μ := (memLp_two_iff_integrable_sq hZm.aestronglyMeasurable).mpr (by
    simpa only [Z, ← pow_mul, Nat.mul_comm j 2] using hMom)
  have hZ0 : 0 ≤ᵐ[μ] Z := Filter.Eventually.of_forall fun w => pow_nonneg (euclideanNorm_nonneg _) _
  have hVb : ∀ᵐ w ∂μ, |V w| ≤ D * U := by
    filter_upwards [Viscous.ae_viscous_stopped_mem_closure hF hQ.isOpen t h0] with w hw
    exact (hψD _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (euclideanNorm_nonneg _) (confinement_euclideanNorm_le_of_mem_closure hd hr hw) _) hD)
  have heq : ∀ w ∉ B, ψ (w t) = V w := by
    intro w hw
    have hs : w ∈ survivalEvent Q t := by
      change (t : ℝ≥0∞) < ContinuousPath.exitTime Q w
      exact lt_of_not_ge hw
    exact congrArg (fun s => ψ (w s)) (exitTimeTrunc_of_mem_survivalEvent hs).symm
  obtain ⟨hi, hbound⟩ := confinement_remove_rare hB
    (hψ.measurable.comp (ContinuousPath.measurable_coordinateProcess t)).aestronglyMeasurable
    hV hZ hZ0 hD (Filter.Eventually.of_forall fun w => hψD (w t)) hVb heq
  have hq : μ.real B ≤ gamma ^ (100 : ℕ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hExit).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg hg _))
  have hgpow : gamma ^ (100 : ℕ) = (gamma ^ (50 : ℕ)) ^ (2 : ℕ) := by rw [← pow_mul]
  have hqs : Real.sqrt (μ.real B) ≤ gamma ^ (50 : ℕ) := by
    have h := Real.sqrt_le_sqrt hq
    rwa [hgpow, Real.sqrt_sq (pow_nonneg hg _)] at h
  have hq' : μ.real B ≤ gamma ^ (50 : ℕ) :=
    hq.trans (pow_le_pow_of_le_one hg hg1 (by norm_num))
  have hMs : Real.sqrt (∫ w, Z w ^ (2 : ℕ) ∂μ) ≤ M := by
    have hm : (∫ w, Z w ^ (2 : ℕ) ∂μ) ≤ M ^ (2 : ℕ) := by
      simpa only [Z, ← pow_mul, Nat.mul_comm j 2] using hMomB
    exact (Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq hM)
  refine ⟨hi, hbound.trans ?_⟩
  have h1 := mul_le_mul hMs hqs (Real.sqrt_nonneg _) hM
  have h2 := mul_le_mul_of_nonneg_left hq' (show 0 ≤ U by dsimp only [U]; positivity)
  calc
    _ ≤ D * (M * gamma ^ (50 : ℕ) + U * gamma ^ (50 : ℕ)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD
    _ = _ := by dsimp only [U]; ring

end SpontaneousStochasticity.DisplacementMoments
