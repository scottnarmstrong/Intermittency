module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.InteriorContinuity
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PenalizationInterior
import AnomalousScaling.Prelim.Measurability.Stability

/-!
# Interior regularity with a constant uniform in the coefficient field

AZ, `sections/14-increments.tex:193`: along a uniformly convergent sequence of continuous fields
with symmetric part `ν Id`, the solutions are Hölder continuous near an interior point with a common
bound. The freezing radius at the point is chosen for the limit field, with half of the contrast
threshold; it then serves all fields which are close to the limit.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem normalizedFrozenCoeff_sub_one {ν : ℝ} (hν : 0 < ν) (a : CoeffField d)
    (z y : Vec d) : normalizedFrozenCoeff ν a z y - (1 : Mat d) = ν⁻¹ • (a y - a z) := by
  have h : a y - (a z - ν • (1 : Mat d)) = (a y - a z) + ν • (1 : Mat d) := by abel
  rw [normalizedFrozenCoeff, h, smul_add, smul_smul, inv_mul_cancel₀ hν.ne', one_smul,
    add_sub_cancel_right]

/-- Small matrices have small action. -/
private theorem exists_applyMat_le (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ A : Mat d, ‖A‖ ≤ η → ‖HilbertVec.applyMat A‖ ≤ δ := by
  have h := (matrixToHilbertOperator (d := d)).continuous.tendsto 0
  rw [map_zero] at h
  obtain ⟨η, hη, H⟩ := Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall |>.1
    h δ hδ
  exact ⟨η, hη, fun A hA ↦
    mem_closedBall_zero_iff.1 (H A (mem_closedBall_zero_iff.2 hA))⟩

/-- Near an interior point `z`, one radius `s` and one Hölder constant, proportional to the energy,
serve the solutions of all the fields close to `b`. -/
theorem exists_uniform_holder [NeZero d] (hd : 2 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    {ν : ℝ} (hν : 0 < ν) {b : CoeffField d} (hbc : ContinuousOn b U) {z : Vec d} (hz : z ∈ U) :
    ∃ s > (0 : ℝ), euclideanBall z s ⊆ U ∧ ∃ η > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ a : CoeffField d, (∀ y, symmPart (a y) = ν • (1 : Mat d)) → ContinuousOn a U →
      (∀ y ∈ U, ‖a y - b y‖ ≤ η) →
      ∀ u : H1Function U, IsScalarForcedWeakSolution a U (fun _ ↦ 0) u →
      ∃ v : Vec d → ℝ, ContinuousOn v (euclideanBall z (s / 2)) ∧
        v =ᵐ[volume.restrict (euclideanBall z s)] u.toFun ∧
        EuclideanHolderBoundOn (euclideanBall z (s / 2)) (1 / 2 : ℝ)
          (K * ‖u.gradToHilbertVectorL2‖) v := by
  classical
  set δ := smallContrastThreshold d (1 / 2 : ℝ) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    unfold smallContrastThreshold
    positivity
  obtain ⟨η, hη, H⟩ := exists_applyMat_le d hδ
  have hη' : 0 < ν * η / 3 := by positivity
  obtain ⟨s₁, hs₁, hb⟩ := Metric.continuousAt_iff.1 (hbc.continuousAt (hU.mem_nhds hz)) _ hη'
  obtain ⟨s₂, hs₂, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  set s := min s₁ s₂
  have hs : 0 < s := lt_min hs₁ hs₂
  have hdist : ∀ y ∈ euclideanBall z s, dist y z < s := fun y hy ↦
    euclideanBall_subset_metricBall hs hy
  have hBU : euclideanBall z s ⊆ U := fun y hy ↦ hsub ((hdist y hy).trans_le (min_le_right _ _))
  have hBo := isOpen_euclideanBall z s
  refine ⟨s, hs, hBU, ν * η / 3, hη', smallContrastZerothSchauderConstant d *
    s ^ (1 - (1 / 2 : ℝ) - (d : ℝ) / 2), mul_nonneg
      (smallContrastZerothSchauderConstant_nonneg d) (Real.rpow_nonneg hs.le _), ?_⟩
  intro a has hac hab u hu
  let uB : H1Function (euclideanBall z s) := u.restrict hBo hBU
  have hu0 : IsMatrixDivFormWeakSolutionZerothOrderOn a U u (fun _ ↦ 0) 0 := fun φ ↦ by
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, sub_zero] using hu.2 φ
  have hu1 := isMatrixDivFormWeakSolutionZerothOrderOn_const_smul_zero (c := ν⁻¹)
    ((isMatrixDivFormWeakSolutionZerothOrderOn_sub_skew_const_iff
      (sub_scalar_one_isSkew_of_symmPart_eq (has z))).2
        (isMatrixDivFormWeakSolutionZerothOrderOn_restrict hU hBo hBU hu0))
  simp only [mul_zero] at hu1
  let A : CoeffField d := fun x i j ↦
    if x ∈ euclideanBall z s then normalizedFrozenCoeff ν a z x i j else 0
  have hA : ∀ x ∈ euclideanBall z s, A x = normalizedFrozenCoeff ν a z x := fun x hx ↦ by
    funext i j
    exact ite_eq_left hx
  have hAm : Measurable A := by
    have hc : ContinuousOn (normalizedFrozenCoeff ν a z) (euclideanBall z s) :=
      (continuousOn_normalizedFrozenCoeff (hac.sub continuousOn_const) z).mono hBU
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
    exact (continuousOn_pi.1 (continuousOn_pi.1 hc i) j).measurable_piecewise continuousOn_const
      hBo.measurableSet
  have hAd : CoefficientIdentityDistanceLE (euclideanBall z s) A δ := by
    filter_upwards [ae_restrict_mem hBo.measurableSet] with y hy
    rw [hA y hy, normalizedFrozenCoeff_sub_one hν]
    refine H _ ?_
    have h1 := hab y (hBU hy)
    have h2 := hab z hz
    have h3 : ‖b y - b z‖ < ν * η / 3 := by
      rw [← dist_eq_norm]
      exact hb ((hdist y hy).trans_le (min_le_left _ _))
    have h4 : ‖a y - a z‖ ≤ ν * η := by
      rw [show a y - a z = (a y - b y) + (b y - b z) - (a z - b z) by abel]
      refine (norm_sub_le _ _).trans ?_
      have := norm_add_le (a y - b y) (b y - b z)
      linarith only [h1, h2, h3, this]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hν.le), inv_mul_le_iff₀ hν]
    exact h4
  have hu2 : IsMatrixDivFormWeakSolutionZerothOrderOn A (euclideanBall z s) uB (fun _ ↦ 0) 0 := by
    intro φ
    refine (setIntegral_congr_fun hBo.measurableSet fun x hx ↦ ?_).trans (hu1 φ)
    simp only [hA x hx]
    rfl
  obtain ⟨v, hvc, hva, hvh⟩ := schauder_holder_euclideanBall_zerothOrder z hs hd
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1) hδ.le le_rfl hAm hAd hu2
      (show MemScalarLInfOn _ (fun _ ↦ 0) from MemLp.zero)
  refine ⟨v, hvc, hva, euclideanHolderBoundOn_mono ?_ hvh⟩
  have h0 : scalarLInfSizeOn (euclideanBall z s) (fun _ ↦ (0 : ℝ)) = 0 := by
    unfold scalarLInfSizeOn
    simp only [eLpNorm_fun_zero, ENNReal.toReal_zero]
  have hG : vectorLpSizeOn (euclideanBall z s) 2 uB.grad ≤ ‖u.gradToHilbertVectorL2‖ := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    have hm : AEStronglyMeasurable (hilbertifyVecField u.grad) (volume.restrict U) :=
      (Lp.aestronglyMeasurable u.gradToHilbertVectorL2).congr u.coeFn_gradToHilbertVectorL2
    rw [eLpNorm_congr_ae u.coeFn_gradToHilbertVectorL2, ENNReal.ofReal_ofNat]
    refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ (Measure.restrict_mono hBU le_rfl))
    simp only [euclideanNorm_eq_norm_ofVec]
    exact eLpNorm_norm _ (hm.mono_measure (Measure.restrict_mono hBU le_rfl))
  rw [h0, mul_zero, add_zero, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hG (mul_nonneg
    (smallContrastZerothSchauderConstant_nonneg d) (Real.rpow_nonneg hs.le _))

end AnomalousScaling
