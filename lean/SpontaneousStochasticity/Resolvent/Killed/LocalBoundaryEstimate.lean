module

public import SpontaneousStochasticity.Resolvent.Killed.ReflectionEnergy
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
public import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionBox
public import Homogenization.Sobolev.Foundations.AxisCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryLocalRepresentative
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Homogenization.Sobolev.PotentialSolenoidalL2

/-!
# Local boundary estimates uniform in positive viscosity

Freezing at a closed-cube point uses a radius chosen at the viscosity lower
bound. The odd extension on that ball has controlled gradient energy and
bounded forcing, so the scalar Schauder estimate is uniform in viscosity.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory
open DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ}

/-- The normalized coefficient differs from the identity by the scaled stream increment. -/
theorem killed_normalizedFrozenCoeff (k : CoeffField d) (x y : Vec d)
    {nu : ℝ} (hnu : nu ≠ 0) :
    normalizedFrozenCoeff nu (fun z => nu • (1 : Mat d) + k z) x y - (1 : Mat d) =
      nu⁻¹ • (k y - k x) := by
  ext i j
  simp only [normalizedFrozenCoeff, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  field_simp
  ring

private theorem killed_normalized_contrast (k : CoeffField d) (x y : Vec d)
    {m nu delta : ℝ} (hm : 0 < m) (hnu : m ≤ nu)
    (h : ‖HilbertVec.applyMat
      (normalizedFrozenCoeff m (fun z => m • (1 : Mat d) + k z) x y - (1 : Mat d))‖ ≤ delta) :
    ‖HilbertVec.applyMat
      (normalizedFrozenCoeff nu (fun z => nu • (1 : Mat d) + k z) x y - (1 : Mat d))‖ ≤ delta := by
  have hn : 0 < nu := hm.trans_le hnu
  rw [killed_normalizedFrozenCoeff k x y hn.ne']
  rw [killed_normalizedFrozenCoeff k x y hm.ne'] at h
  change ‖matrixToHilbertOperator (nu⁻¹ • (k y - k x))‖ ≤ delta
  change ‖matrixToHilbertOperator (m⁻¹ • (k y - k x))‖ ≤ delta at h
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm.le)] at h
  exact (mul_le_mul_of_nonneg_right (inv_anti₀ hm hnu) (norm_nonneg _)).trans h

private theorem killed_grad_norm_sq {Q : Set (Vec d)} (u : H1Function Q) :
    ‖u.gradToHilbertVectorL2‖ ^ 2 = ∫ y in Q, vecDot (u.grad y) (u.grad y) := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_toHilbertVectorL2OfVecField_eq_integral u.grad_memVectorL2 u.grad_memVectorL2

/-- The gradient size at exponent two is its Hilbert-space norm. -/
theorem killed_vectorLpSize_grad {Q : Set (Vec d)} (u : H1Function Q) :
    vectorLpSizeOn Q 2 u.grad = ‖u.gradToHilbertVectorL2‖ := by
  have hL := memHilbertVectorL2_hilbertifyVecField u.grad_memVectorL2
  have he : (fun y => euclideanNorm (u.grad y)) = fun y => ‖hilbertifyVecField u.grad y‖ :=
    funext fun _ => euclideanNorm_eq_norm_ofVec _
  rw [vectorLpSizeOn, ENNReal.ofReal_ofNat, he]
  change (eLpNorm (fun y => ‖hilbertifyVecField u.grad y‖) 2 (volumeMeasureOn Q)).toReal = _
  rw [eLpNorm_norm _ hL.aestronglyMeasurable, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae u.coeFn_gradToHilbertVectorL2).symm

/-- Control the gradient norm of the odd extension by the original gradient norm. -/
theorem killed_reflected_gradient_norm {Q : Set (Vec d)}
    {x : Vec d} {R : ℝ} {S : Finset (Fin d)} {sigma : Fin d → ℝ}
    (hs : ∀ i ∈ S, |sigma i| = 1)
    (hsub : ballSector x R S sigma ⊆ Q)
    (u : H1Function Q) (w : H1Function (euclideanBall x R))
    (hval : ∀ y ∈ ballSector x R S sigma, w.toFun y = u.toFun y)
    (hodd : ∀ i ∈ S, ∀ y, w.toFun (coordFaceReflection (x i) i y) = -w.toFun y) :
    ‖w.gradToHilbertVectorL2‖ ≤ Real.sqrt ((2 : ℝ) ^ d) * ‖u.gradToHilbertVectorL2‖ := by
  let W := ballSector x R S sigma
  have hW : IsOpen W := isOpen_partialReflectedBallSector x R S sigma ∅
  have hWB : W ⊆ euclideanBall x R := fun _ hy => hy.1
  let uw := u.restrict hW hsub
  let ww := w.restrict hW hWB
  have hg := h1grad_ae_eq_of_toFun_ae_eq hW (u := ww) (v := uw) <|
    (ae_restrict_iff' hW.measurableSet).2 (Filter.Eventually.of_forall hval)
  have he : (∫ y in W, vecDot (w.grad y) (w.grad y)) =
      ∫ y in W, vecDot (u.grad y) (u.grad y) := by
    apply integral_congr_ae
    filter_upwards [hg] with y hy
    change w.grad y = u.grad y at hy
    rw [hy]
  have hi : (∫ y in W, vecDot (u.grad y) (u.grad y)) ≤ ‖u.gradToHilbertVectorL2‖ ^ 2 := by
    rw [killed_grad_norm_sq]
    exact setIntegral_mono_set
      (integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 u.grad_memVectorL2)
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _) (Filter.Eventually.of_forall hsub)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (by positivity), killed_grad_norm_sq, killed_oddReflection_energy hs w hodd, he]
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      ((Finset.card_le_univ S).trans_eq (Fintype.card_fin d))) (sq_nonneg _))

private theorem killed_zerothOrder_reindex {U V : Set (Vec d)} {a : CoeffField d}
    {u : H1Function U} {g : Vec d → ℝ} (h : U = V)
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a U u g 0) :
    IsMatrixDivFormWeakSolutionZerothOrderOn a V (h1FunctionOfSetEq h u) g 0 := by
  cases h
  exact hu

/-- A fixed neighbourhood of any closed-cube point has a scalar half-Hölder
estimate uniform over viscosities above a prescribed positive lower bound. -/
theorem killed_boundary_local_scalar_estimate [NeZero d] (hd : 2 ≤ d)
    (z : Vec d) {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {k : CoeffField d} (hk : ∀ y, matTranspose (k y) = -k y) (hkm : Measurable k)
    (hc : ContinuousOn k {y | MemAxisCubeClosure z L y})
    (x : Vec d) (hx : MemAxisCubeClosure z L x) :
    ∃ R > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {nu M : ℝ}, m ≤ nu → 0 ≤ M →
      ∀ {g : Vec d → ℝ}, MemScalarLInfOn (axisCube z L) g →
      (∀ᵐ y ∂volume.restrict (axisCube z L), |g y| ≤ M) →
      ∀ (u : H10Function (axisCube z L)),
      IsScalarForcedWeakSolution (fun y => nu • (1 : Mat d) + k y) (axisCube z L) g u.toH1Function →
      ∃ V : Vec d → ℝ, ContinuousOn V (euclideanBall x R) ∧
        V =ᵐ[volume.restrict (euclideanBall x R ∩ axisCube z L)] u.toH1Function.toFun ∧
        EuclideanHolderBoundOn (euclideanBall x R) (1 / 2)
          (C * (‖u.toH1Function.gradToHilbertVectorL2‖ + M)) V := by
  let δ := smallContrastThreshold d (1 / 2 : ℝ)
  have hδ : 0 < δ := by dsimp [δ, smallContrastThreshold]; positivity
  have hc' (nu : ℝ) : ContinuousOn (fun y => nu • (1 : Mat d) + k y - nu • (1 : Mat d))
      {y | MemAxisCubeClosure z L y} := by
    simpa only [add_comm (nu • (1 : Mat d)), add_sub_cancel_right] using hc
  obtain ⟨R, hR, hclear, hfreeze⟩ := exists_boundary_freezing_radius z hL hm (hc' m) hx hδ
  let D := smallContrastZerothSchauderConstant d
  let A := R ^ (1 - 1 / 2 - (d : ℝ) / 2) * Real.sqrt ((2 : ℝ) ^ d)
  let B := R ^ (2 - 1 / 2 : ℝ) * ((2 : ℝ) ^ d * m⁻¹)
  have hD : 0 ≤ D := smallContrastZerothSchauderConstant_nonneg d
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨R / 2, half_pos hR, D * (A + B), by positivity, ?_⟩
  intro nu M hnu hM g hg hgM u hu
  have hn : 0 < nu := hm.trans_le hnu
  let a : CoeffField d := fun y => nu • (1 : Mat d) + k y
  have ha : Measurable a := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact measurable_const.add ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hkm))
  let S := axisCubeFaceSet z L x
  let sigma := axisCubeFaceOrientation z x
  have hs : ∀ i ∈ S, |sigma i| = 1 := fun i _ => abs_axisCubeFaceOrientation z x i
  let W := ballSector x R S sigma
  have hWeq : euclideanBall x R ∩ axisCube z L = W :=
    euclideanBall_inter_axisCube_eq_ballSector z hL hR x hclear
  have hWopen : IsOpen W := isOpen_partialReflectedBallSector x R S sigma ∅
  have hWQ : W ⊆ axisCube z L := fun y hy => (hWeq.symm ▸ hy).2
  have hWB : W ⊆ euclideanBall x R := fun y hy => (hWeq.symm ▸ hy).1
  let : IsFiniteMeasure (volume.restrict W) :=
    (isOpenBoundedConvexDomain_partialReflectedBallSector x hR S sigma ∅).isFiniteMeasure_restrict_volume
  let aF := normalizedFrozenCoeff nu a x
  have hbound (y : Vec d) (hy : y ∈ W) :
      ‖HilbertVec.applyMat (aF y - (1 : Mat d))‖ ≤ δ :=
    killed_normalized_contrast k x y hm hnu
      (hfreeze y (hWB hy) (axisCube_subset_closureSet z L (hWQ hy)))
  have hcontrast : CoefficientIdentityDistanceLE W aF δ := by
    filter_upwards [ae_restrict_mem hWopen.measurableSet] with y hy
    exact hbound y hy
  let uW := u.toH1Function.restrict hWopen hWQ
  have huQ : IsMatrixDivFormWeakSolutionZerothOrderOn a (axisCube z L) u.toH1Function g 0 := by
    intro w
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, sub_zero] using hu.2 w
  have huW : IsMatrixDivFormWeakSolutionZerothOrderOn a W uW g 0 :=
    isMatrixDivFormWeakSolutionZerothOrderOn_restrict (isOpen_axisCube z L) hWopen hWQ huQ
  have hskew : matTranspose (a x - nu • (1 : Mat d)) = -(a x - nu • (1 : Mat d)) :=
    sub_scalar_one_isSkew_of_symmPart_eq (killed_viscous_symmPart (hk x) nu)
  have hweak : IsMatrixDivFormWeakSolutionZerothOrderOn aF W uW (fun y => nu⁻¹ * g y) 0 :=
    isMatrixDivFormWeakSolutionZerothOrderOn_smul_coeff
      ((isMatrixDivFormWeakSolutionZerothOrderOn_sub_skew_const_iff hskew).2 huW)
  have htrace : LocalizedZeroTraceFunctionOn W (euclideanBall x R) uW.toFun := by
    apply localizedZeroTraceFunctionOn_of_memH10_of_inter_subset hWopen hWQ _ u
    intro y hy
    exact hWeq ▸ ⟨hy.1, hy.2⟩
  have hgL2 := (memScalarL2_of_memScalarLInfOn_of_subset hWQ hg).const_mul nu⁻¹
  have hgB : ∀ᵐ y ∂volume.restrict W, |nu⁻¹ * g y| ≤ nu⁻¹ * M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hgM] with y hy
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn.le)
  have hEll := isEllipticFieldOn_normalizedFrozenCoeff hWopen.measurableSet hn
    (fun y => killed_viscous_symmPart (hk y) nu) (hc' nu)
    (hWQ.trans (axisCube_subset_closureSet z L)) x hδ.le hbound
  have hflux : ∀ i : Fin d, MemLp (fun y => matVecMul (aF y) (uW.grad y) i) 2
      (volume.restrict W) := fun i =>
    memLp_pi_iff.1 (memVectorL2_matVecMul_of_isEllipticFieldOn hEll uW.grad_memVectorL2) i
  obtain ⟨w, b, q, hb, hbc, hqL2, hqM, -, hw, hval, hodd, -⟩ :=
    exists_oddReflection_weakSolution_chain hR hs (mul_nonneg (inv_nonneg.mpr hn.le) hM)
      (measurable_normalizedFrozenCoeff ha x) hcontrast uW htrace hgL2 hgB hflux hweak S
      (Finset.Subset.rfl)
  have hset : partialReflectedBallSector x R S sigma S = euclideanBall x R :=
    partialReflectedBallSector_self x R S sigma
  let v := h1FunctionOfSetEq hset w
  have hbc' : CoefficientIdentityDistanceLE (euclideanBall x R) b δ := by
    rwa [hset] at hbc
  have hqM' : ∀ᵐ y ∂volume.restrict (euclideanBall x R), ‖q y‖ ≤ 2 ^ S.card * (nu⁻¹ * M) :=
    ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hqM)
  have hq := memLp_top_of_bound ((hqL2.restrict (euclideanBall x R)).aestronglyMeasurable)
    _ hqM'
  obtain ⟨V, hVc, hVae, hVH⟩ :=
    schauder_holder_euclideanBall_zerothOrder x hR hd
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1) hδ.le le_rfl hb hbc'
      (killed_zerothOrder_reindex hset hw) hq
  have hv : ∀ y ∈ W, v.toFun y = u.toH1Function.toFun y := by
    intro y hy
    rw [h1FunctionOfSetEq_toFun]
    exact hval y hy
  have hvodd : ∀ i ∈ S, ∀ y, v.toFun (coordFaceReflection (x i) i y) = -v.toFun y := by
    intro i hi y
    simpa only [v, h1FunctionOfSetEq_toFun] using hodd i hi y
  have hgrad := killed_reflected_gradient_norm hs hWQ
    u.toH1Function v hv hvodd
  have hqSize : scalarLInfSizeOn (euclideanBall x R) q ≤ (2 : ℝ) ^ d * m⁻¹ * M := by
    have hqC := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hqM')
    have hne : 0 ≤ (2 : ℝ) ^ S.card * (nu⁻¹ * M) := by positivity
    rw [ENNReal.toReal_ofReal hne] at hqC
    rw [scalarLInfSizeOn, eLpNorm_exponent_top hq.aestronglyMeasurable]
    refine hqC.trans ?_
    have hpow : (2 : ℝ) ^ S.card ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num)
      ((Finset.card_le_univ S).trans_eq (Fintype.card_fin d))
    calc
      (2 : ℝ) ^ S.card * (nu⁻¹ * M) = 2 ^ S.card * nu⁻¹ * M := by rw [mul_assoc]
      _ ≤ 2 ^ d * m⁻¹ * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hpow (inv_anti₀ hm hnu) (by positivity) (by positivity)) hM
  have hsub : euclideanBall x (R / 2) ⊆ euclideanBall x R :=
    euclideanBall_subset_euclideanBall (by positivity) (by linarith only [hR])
  refine ⟨V, hVc, ?_, ?_⟩
  · have hsetsub : euclideanBall x (R / 2) ∩ axisCube z L ⊆ W :=
      fun y hy => hWeq ▸ ⟨hsub hy.1, hy.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hy => hsub hy.1) hVae,
      ae_restrict_mem ((isOpen_euclideanBall x (R / 2)).inter (isOpen_axisCube z L)).measurableSet]
      with y hy hyset
    exact hy.trans (hv y (hsetsub hyset))
  · intro y hy y' hy'
    refine (hVH y hy y' hy').trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (euclideanNorm_nonneg _) _))
    change D * _ ≤ D * (A + B) * _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD
    rw [killed_vectorLpSize_grad]
    have h₁ := mul_le_mul_of_nonneg_left hgrad
      (Real.rpow_nonneg hR.le (1 - 1 / 2 - (d : ℝ) / 2))
    have h₂ := mul_le_mul_of_nonneg_left hqSize (Real.rpow_nonneg hR.le (2 - 1 / 2))
    have h₃ : A * ‖u.toH1Function.gradToHilbertVectorL2‖ + B * M ≤
        (A + B) * (‖u.toH1Function.gradToHilbertVectorL2‖ + M) := by
      nlinarith only [mul_nonneg hA hM, mul_nonneg hB (norm_nonneg u.toH1Function.gradToHilbertVectorL2)]
    exact (by simpa only [A, B, mul_assoc] using add_le_add h₁ h₂ :
      _ ≤ A * ‖u.toH1Function.gradToHilbertVectorL2‖ + B * M).trans h₃

end SpontaneousStochasticity.Resolvent
