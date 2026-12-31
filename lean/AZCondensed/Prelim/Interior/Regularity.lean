module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.InteriorContinuity
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PenalizationInterior

/-!
# Uniform interior regularity for equicontinuous scalar-skew coefficients

The small-contrast estimate is applied after freezing each coefficient at the
same centre. The scale of freezing is uniform for an equicontinuous family.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open DivergenceFormProcess.Form
open scoped ENNReal Topology

namespace AZCondensed.Prelim

variable {d : ℕ} {U : Set (Vec d)}

private theorem interior_ballTransfer_vector {a : CoeffField d} (z : Vec d)
    {r : ℝ} (hr : 0 < r) {u : H1Function (euclideanBall z r)} {f : Vec d → Vec d}
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a (euclideanBall z r) u 0 f) :
    IsMatrixDivFormWeakSolutionZerothOrderOn (ballCoeff a z r) (smallContrastUnitBall d)
      (ballTransfer z hr u) 0 (fun x ↦ f (ballChart z r x)) := by
  intro ψ
  let A (y : Vec d) := vecDot (matVecMul (a y) (u.grad y))
    (ψ.toH1Function.grad (r⁻¹ • (y - z)))
  let B (y : Vec d) := vecDot (f y) (ψ.toH1Function.grad (r⁻¹ • (y - z)))
  have hφ := hu (ballTestTransfer z hr ψ)
  simp only [ballTestTransfer_grad, Pi.zero_apply, zero_mul, integral_zero, zero_sub,
    vecDot_smul_right, integral_const_mul] at hφ
  have he : (∫ y in euclideanBall z r, A y) = -(∫ y in euclideanBall z r, B y) := by
    apply mul_left_cancel₀ (inv_ne_zero hr.ne')
    rw [mul_neg]
    exact hφ
  have hinv (x : Vec d) : r⁻¹ • (r • x + z - z) = x := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, ballTransfer_grad]
  have hA := setIntegral_comp_ballChart z hr A
  have hB := setIntegral_comp_ballChart z hr B
  simp only [A, B, hinv] at hA hB
  change (∫ x in smallContrastUnitBall d, vecDot (matVecMul (a (r • x + z))
    (u.grad (r • x + z))) (ψ.toH1Function.grad x)) =
    -(∫ x in smallContrastUnitBall d, vecDot (f (r • x + z)) (ψ.toH1Function.grad x))
  rw [hA, hB, he, mul_neg]

private theorem interior_vector_freeze {ν : ℝ} {a : CoeffField d} {u : H1Function U}
    {f : Vec d → Vec d} (z : Vec d) (hs : symmPart (a z) = ν • (1 : Mat d))
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a U u 0 f) :
    IsMatrixDivFormWeakSolutionZerothOrderOn (normalizedFrozenCoeff ν a z) U u 0
      (fun x ↦ ν⁻¹ • f x) := by
  have h := (isMatrixDivFormWeakSolutionZerothOrderOn_sub_skew_const_iff
    (sub_scalar_one_isSkew_of_symmPart_eq hs)).2 hu
  intro φ
  have hφ := h φ
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] at hφ ⊢
  simp_rw [normalizedFrozenCoeff, smul_matVecMul, vecDot_smul_left, integral_const_mul]
  rw [hφ, mul_neg]

private theorem interior_vector_holder [NeZero d] (hd : 2 ≤ d) (hU : IsOpen U)
    {ν : ℝ} {a : CoeffField d} (hc : Continuous a) {z : Vec d}
    (hs : symmPart (a z) = ν • (1 : Mat d)) {r : ℝ} (hr : 0 < r)
    (hrU : euclideanBall z r ⊆ U)
    (hsmall : CoefficientIdentityDistanceLE (euclideanBall z r) (normalizedFrozenCoeff ν a z)
      (smallContrastThreshold d (1 / 2)))
    {u : H1Function U} {g : Vec d → HilbertVec d} (hg : MemLp g ⊤ (volume.restrict U))
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a U u 0 (fun x ↦ (g x).toVec))
    (G : ℝ) (hG : ‖u.gradToHilbertVectorL2‖ ≤ G) :
    let C := r ^ (1 - (1 / 2 : ℝ)) * (smallContrastZerothSchauderConstant d *
      (r ^ (-(d : ℝ) / 2) * G + (1 - (1 / 2 : ℝ))⁻¹ *
        vectorLpSizeOn (smallContrastUnitBall d) (schauderSourceExponent d (1 / 2))
          (fun x ↦ ν⁻¹ • (g (ballChart z r x)).toVec)))
    ∃ v : Vec d → ℝ, ContinuousOn v (euclideanBall z (r / 2)) ∧
        v =ᵐ[volume.restrict (euclideanBall z (r / 2))] u.toFun ∧
        EuclideanHolderBoundOn (euclideanBall z (r / 2)) (1 / 2) C v := by
  let B := euclideanBall z r
  let w := u.restrict (isOpen_euclideanBall z r) hrU
  let f := fun x ↦ ν⁻¹ • (g x).toVec
  let f' := fun x ↦ f (ballChart z r x)
  have hw := interior_vector_freeze z hs
    (isMatrixDivFormWeakSolutionZerothOrderOn_restrict hU (isOpen_euclideanBall z r) hrU hu)
  have hmeas : Measurable (normalizedFrozenCoeff ν a z) := by
    apply Continuous.measurable
    exact (continuous_const : Continuous (fun _ : Vec d ↦ ν⁻¹)).smul
      (hc.sub (continuous_const : Continuous (fun _ : Vec d ↦ a z - ν • (1 : Mat d))))
  have : IsFiniteMeasure (volume.restrict B) :=
    (isOpenBoundedConvexDomain_euclideanBall z hr).isFiniteMeasure_restrict_volume
  have hgB := (hg.mono_measure (Measure.restrict_mono hrU le_rfl)).const_smul ν⁻¹
  have hgBp := hgB.mono_exponent (show ENNReal.ofReal (schauderSourceExponent d (1 / 2)) ≤ ⊤ from le_top)
  have hgmap : MemLp (fun x ↦ ν⁻¹ • g x) (ENNReal.ofReal (schauderSourceExponent d (1 / 2)))
      ((volume.restrict (smallContrastUnitBall d)).map (ballChart z r)) := by
    rw [map_ballChart_volume_restrict z hr]
    exact hgBp.smul_measure ENNReal.ofReal_ne_top
  have hgchart := (measurableEmbedding_ballChart z hr).memLp_map_measure_iff.mp hgmap
  have hdata : MemVectorLpOn (smallContrastUnitBall d) (schauderSourceExponent d (1 / 2)) f' := by
    exact hgchart
  obtain ⟨-, v, hv, hvae, hholder⟩ := schauder_interior_holder_zerothOrder hd
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1)
    (smallContrastThreshold_nonneg d (by norm_num : (1 / 2 : ℝ) ≤ 1)) le_rfl
    (measurable_ballCoeff hmeas z hr) (coefficientIdentityDistanceLE_ballCoeff z hr hsmall)
    (interior_ballTransfer_vector z hr hw) MemLp.zero hdata
  let K := r ^ (-(d : ℝ) / 2) * G + (1 - (1 / 2 : ℝ))⁻¹ *
        vectorLpSizeOn (smallContrastUnitBall d) (schauderSourceExponent d (1 / 2)) f'
  have hgrad : vectorLpSizeOn B 2 w.grad ≤ G :=
    (vectorLpSizeOn_grad_le_norm_gradToHilbertVectorL2 hrU u).trans hG
  have hsize : smallContrastZerothOrderDataSize d (1 / 2) (ballTransfer z hr w) f' 0 ≤ K := by
    unfold smallContrastZerothOrderDataSize smallContrastDataSize scalarLInfSizeOn K
    rw [vectorLpSizeOn_two_ballTransfer_grad z hr w, eLpNorm_zero, ENNReal.toReal_zero, add_zero]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hgrad (Real.rpow_nonneg hr.le _)) _
  have hmaps : Set.MapsTo (ballChartInv z r) (euclideanBall z (r / 2))
      (smallContrastBall d (1 / 2)) := by
    intro y hy
    refine (ballChart_mem_euclideanBall_iff z hr (ballChartInv z r y)).1 ?_
    rw [ballChart_ballChartInv z hr, show r * (1 / 2 : ℝ) = r / 2 by ring]
    exact hy
  have hsub : euclideanBall z (r / 2) ⊆ B :=
    euclideanBall_subset_euclideanBall (by positivity) (by linarith)
  refine ⟨fun y ↦ r * v (ballChartInv z r y),
    continuousOn_const.mul (hv.comp (continuous_ballChartInv z r).continuousOn hmaps), ?_, ?_⟩
  · have hpull := (quasiMeasurePreserving_ballChartInv z hr).ae hvae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hpull] with y hy
    have hy' : v (ballChartInv z r y) = r⁻¹ * u.toFun (r • ballChartInv z r y + z) := by
      rw [ballTransfer_toFun] at hy
      exact hy
    rw [hy', show r • ballChartInv z r y + z = y from ballChart_ballChartInv z hr y,
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · apply euclideanHolderBoundOn_mono _ (holderBound_of_ballTransfer z hr hholder)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsize (smallContrastZerothSchauderConstant_nonneg d))
      (Real.rpow_nonneg hr.le _)

/-- A common interior Hölder modulus for a locally equicontinuous family of
continuous model coefficients and weak solutions with bounded gradient energy. -/
theorem model_weakSolution_localHolder_family [NeZero d] (hd : 2 ≤ d) (hU : IsOpen U)
    {ι : Type*} {ν : ℝ} (hν : 0 < ν) (a : ι → CoeffField d)
    (hc : ∀ i, Continuous (a i))
    (hs : ∀ i x, symmPart (a i x) = ν • (1 : Mat d))
    (heq : EquicontinuousOn (fun i x ↦ matrixToHilbertOperator (a i x)) U)
    (u : ι → H1Function U) (g : Vec d → HilbertVec d) (hg : MemLp g ⊤ (volume.restrict U))
    (hu : ∀ i, IsMatrixDivFormWeakSolutionZerothOrderOn (a i) U (u i) 0 (fun x ↦ (g x).toVec))
    (G : ℝ) (hG : ∀ i, ‖(u i).gradToHilbertVectorL2‖ ≤ G) :
    ∃ v : ι → Vec d → ℝ,
      (∀ i, ContinuousOn (v i) U ∧ v i =ᵐ[volume.restrict U] (u i).toFun) ∧
      ∀ z ∈ U, ∃ r > 0, euclideanBall z r ⊆ U ∧
        ∃ C : ℝ, ∀ i, EuclideanHolderBoundOn (euclideanBall z r) (1 / 2) C (v i) := by
  let δ := smallContrastThreshold d (1 / 2 : ℝ)
  have hδ : 0 < δ := by unfold δ smallContrastThreshold; positivity
  have hlocal (z : Vec d) (hz : z ∈ U) : ∃ r > 0, euclideanBall z r ⊆ U ∧
      ∃ C : ℝ, ∀ i, ∃ w : Vec d → ℝ, ContinuousOn w (euclideanBall z r) ∧
        w =ᵐ[volume.restrict (euclideanBall z r)] (u i).toFun ∧
        EuclideanHolderBoundOn (euclideanBall z r) (1 / 2) C w := by
    have he : EquicontinuousAt (fun i x ↦ matrixToHilbertOperator (a i x)) z := by
      have hh := heq z hz
      unfold EquicontinuousWithinAt at hh
      unfold EquicontinuousAt
      rwa [hU.nhdsWithin_eq hz] at hh
    obtain ⟨s, hs0, hclose⟩ := Metric.equicontinuousAt_iff.mp he (ν * δ) (mul_pos hν hδ)
    obtain ⟨t, ht, htU⟩ := Metric.isOpen_iff.mp hU z hz
    let r := min s t
    have hr : 0 < r := lt_min hs0 ht
    have hrU : euclideanBall z r ⊆ U := fun y hy ↦
      htU (Metric.mem_ball.mpr ((Metric.mem_ball.mp (euclideanBall_subset_metricBall hr hy)).trans_le (min_le_right _ _)))
    have hsmall (i : ι) : CoefficientIdentityDistanceLE (euclideanBall z r)
        (normalizedFrozenCoeff ν (a i) z) δ := by
      filter_upwards [ae_restrict_mem (isOpen_euclideanBall z r).measurableSet] with y hy
      have hdist := hclose y ((Metric.mem_ball.mp (euclideanBall_subset_metricBall hr hy)).trans_le (min_le_left _ _)) i
      rw [dist_comm, dist_eq_norm, ← map_sub] at hdist
      have hid : normalizedFrozenCoeff ν (a i) z y - (1 : Mat d) = ν⁻¹ • (a i y - a i z) := by
        unfold normalizedFrozenCoeff
        rw [show a i y - (a i z - ν • (1 : Mat d)) =
          (a i y - a i z) + ν • (1 : Mat d) by abel,
          smul_add, smul_smul, inv_mul_cancel₀ hν.ne', one_smul, add_sub_cancel_right]
      rw [hid]
      change ‖matrixToHilbertOperator (ν⁻¹ • (a i y - a i z))‖ ≤ δ
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hν.le)]
      exact (inv_mul_le_iff₀ hν).mpr hdist.le
    have hhalf : euclideanBall z (r / 2) ⊆ U :=
      (euclideanBall_subset_euclideanBall (by positivity) (by linarith)).trans hrU
    refine ⟨r / 2, half_pos hr, hhalf, r ^ (1 - (1 / 2 : ℝ)) *
      (smallContrastZerothSchauderConstant d * (r ^ (-(d : ℝ) / 2) * G +
        (1 - (1 / 2 : ℝ))⁻¹ * vectorLpSizeOn (smallContrastUnitBall d)
          (schauderSourceExponent d (1 / 2)) (fun x ↦ ν⁻¹ • (g (ballChart z r x)).toVec))),
      fun i ↦ ?_⟩
    exact interior_vector_holder hd hU (hc i) (hs i z) hr hrU (hsmall i) hg (hu i) G (hG i)
  have hrep (i : ι) : ∃ v : Vec d → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] (u i).toFun := by
    apply exists_continuousOn_representative_of_local hU (u i).toFun
    intro z hz
    obtain ⟨r, hr, hrU, C, hC⟩ := hlocal z hz
    obtain ⟨w, hwc, hwae, -⟩ := hC i
    exact ⟨r, hr, hrU, w, hwc, hwae⟩
  choose v hv using hrep
  refine ⟨v, hv, fun z hz ↦ ?_⟩
  obtain ⟨r, hr, hrU, C, hC⟩ := hlocal z hz
  refine ⟨r, hr, hrU, C, fun i x hx y hy ↦ ?_⟩
  obtain ⟨w, hwc, hwae, hwH⟩ := hC i
  have hvae : v i =ᵐ[volume.restrict (euclideanBall z r)] (u i).toFun :=
    ae_restrict_of_ae_restrict_of_subset hrU (hv i).2
  have he : Set.EqOn (v i) w (euclideanBall z r) :=
    eqOn_of_continuousOn_of_ae_eq (isOpen_euclideanBall z r) ((hv i).1.mono hrU) hwc
      (hvae.trans hwae.symm)
  rw [he hx, he hy]
  exact hwH x hx y hy

end AZCondensed.Prelim
