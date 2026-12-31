module

public import SpontaneousStochasticity.Resolvent.Killed.LocalBoundaryEstimate
public import SpontaneousStochasticity.Resolvent.Killed.VectorReflection
import SpontaneousStochasticity.Resolvent.Killed.VectorBallBounds
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryLocalRepresentative
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Homogenization.Sobolev.PotentialSolenoidalL2

/-!
# Local cube-boundary estimates with both loads

Bounded forcing survives the sector reflections. The continuous representative
inherits pointwise oddness and therefore vanishes on the faces in the patch.

Adapted from the Superdiffusion library:
`Algsuperdiff/StochasticProcess/Common/Regularity/Freezing/BoundaryLocalRepresentative.lean`
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

variable {d : ℕ}

private theorem killed_scale_weak_loads {W : Set (Vec d)} {a : CoeffField d}
    {u : H1Function W} {g : Vec d → ℝ} {G : Vec d → Vec d} (c : ℝ)
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a W u g G) :
    IsMatrixDivFormWeakSolutionZerothOrderOn (fun y => c • a y) W u
      (fun y => c * g y) (fun y => c • G y) := by
  intro φ
  have ha :
      (∫ y in W, vecDot (matVecMul (c • a y) (u.grad y)) (φ.grad y)) =
        c * ∫ y in W, vecDot (matVecMul (a y) (u.grad y)) (φ.grad y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only [smul_matVecMul, vecDot_smul_left])
  have hg : (∫ y in W, (c * g y) * φ.toFun y) = c * ∫ y in W, g y * φ.toFun y := by
    simp only [mul_assoc, integral_const_mul]
  have hG :
      (∫ y in W, vecDot (c • G y) (φ.grad y)) = c * ∫ y in W, vecDot (G y) (φ.grad y) := by
    simp only [vecDot_smul_left, integral_const_mul]
  change (∫ y in W, vecDot (matVecMul (c • a y) (u.grad y)) (φ.grad y)) = _
  rw [ha, hg, hG, ← mul_sub]
  exact congrArg (c * ·) (hu φ)

private theorem killed_flux_equation_reindex {U V : Set (Vec d)} (h : U = V)
    {w : H1Function U} {b : CoeffField d} {q : Vec d → ℝ} {P : Vec d → Vec d}
    (hw : ∀ φ : H10Function U,
      (∫ y in U, vecDot (matVecMul (b y) (w.grad y) + P y) (φ.grad y)) =
        ∫ y in U, q y * φ.toFun y) (φ : H10Function V) :
    (∫ y in V, vecDot (matVecMul (b y) ((h1FunctionOfSetEq h w).grad y) + P y) (φ.grad y)) =
      ∫ y in V, q y * φ.toFun y := by
  subst V
  simpa only [h1FunctionOfSetEq_grad] using hw φ

/-- A face-clear ball with sufficiently small frozen coefficient contrast has
a half-Hölder representative for both bounded loads. Its constant is
chosen before the loads, stream and viscosity. -/
theorem killed_boundary_local_vector_estimate [NeZero d] (hd : 2 ≤ d)
    {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : Vec d) {L : ℝ}, 0 < L →
      ∀ (x : Vec d), AxisCubeFaceClearance z L R x →
      ∀ {k : CoeffField d} {nu M N : ℝ}, m ≤ nu → 0 ≤ M → 0 ≤ N →
      (∀ y, matTranspose (k y) = -k y) → Measurable k →
      ContinuousOn k {y | MemAxisCubeClosure z L y} →
      (∀ y ∈ euclideanBall x R, MemAxisCubeClosure z L y →
        ‖matrixToHilbertOperator (k y - k x)‖ ≤ m * smallContrastThreshold d (1 / 2)) →
      ∀ {g : Vec d → ℝ} {G : Vec d → Vec d},
      MemScalarLInfOn (axisCube z L) g → MemLp G ⊤ (volume.restrict (axisCube z L)) →
      (∀ᵐ y ∂volume.restrict (axisCube z L), |g y| ≤ M) →
      (∀ᵐ y ∂volume.restrict (axisCube z L), euclideanNorm (G y) ≤ N) →
      ∀ (u : H10Function (axisCube z L)),
      IsMatrixDivFormWeakSolutionZerothOrderOn (fun y => nu • (1 : Mat d) + k y)
        (axisCube z L) u.toH1Function g G →
      ∃ V : Vec d → ℝ, ContinuousOn V (euclideanBall x (R / 2)) ∧
        V =ᵐ[volume.restrict (euclideanBall x (R / 2) ∩ axisCube z L)] u.toH1Function.toFun ∧
        (∀ y ∈ euclideanBall x (R / 2), MemAxisCubeClosure z L y →
          y ∉ axisCube z L → V y = 0) ∧
        EuclideanHolderBoundOn (euclideanBall x (R / 2)) (1 / 2)
          (C * (‖u.toH1Function.gradToHilbertVectorL2‖ + M + N)) V := by
  let δ := smallContrastThreshold d (1 / 2 : ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ, smallContrastThreshold]; positivity
  obtain ⟨B, hB, hSchauder⟩ := killed_schauder_ball_bounded_loads (d := d) hd hR
  let E := Real.sqrt ((2 : ℝ) ^ d)
  let J := (2 : ℝ) ^ d * m⁻¹
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨B * (E + J), by positivity, ?_⟩
  intro z L hL x hclear k nu M N hnu hM hN hk hkm hc hfreeze g G hg hG hgM hGN u hu
  have hn : 0 < nu := hm.trans_le hnu
  have hc' : ContinuousOn (fun y => nu • (1 : Mat d) + k y - nu • (1 : Mat d))
      {y | MemAxisCubeClosure z L y} := by
    simpa only [add_comm (nu • (1 : Mat d)), add_sub_cancel_right] using hc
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
      ‖HilbertVec.applyMat (aF y - (1 : Mat d))‖ ≤ δ := by
    rw [killed_normalizedFrozenCoeff k x y hn.ne']
    change ‖matrixToHilbertOperator (nu⁻¹ • (k y - k x))‖ ≤ δ
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    have hi := hfreeze y (hWB hy) (axisCube_subset_closureSet z L (hWQ hy))
    calc
      nu⁻¹ * ‖matrixToHilbertOperator (k y - k x)‖ ≤ nu⁻¹ * (m * δ) :=
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hn.le)
      _ ≤ m⁻¹ * (m * δ) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hm hnu) (mul_nonneg hm.le hδ)
      _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  have hcontrast : CoefficientIdentityDistanceLE W aF δ := by
    filter_upwards [ae_restrict_mem hWopen.measurableSet] with y hy
    exact hbound y hy
  let uW := u.toH1Function.restrict hWopen hWQ
  have huW : IsMatrixDivFormWeakSolutionZerothOrderOn a W uW g G :=
    isMatrixDivFormWeakSolutionZerothOrderOn_restrict (isOpen_axisCube z L) hWopen hWQ hu
  have hskew : matTranspose (a x - nu • (1 : Mat d)) = -(a x - nu • (1 : Mat d)) :=
    sub_scalar_one_isSkew_of_symmPart_eq (killed_viscous_symmPart (hk x) nu)
  have hweak : IsMatrixDivFormWeakSolutionZerothOrderOn aF W uW
      (fun y => nu⁻¹ * g y) (fun y => nu⁻¹ • G y) :=
    killed_scale_weak_loads _
      ((isMatrixDivFormWeakSolutionZerothOrderOn_sub_skew_const_iff hskew).2 huW)
  have htrace : LocalizedZeroTraceFunctionOn W (euclideanBall x R) uW.toFun := by
    apply localizedZeroTraceFunctionOn_of_memH10_of_inter_subset hWopen hWQ _ u
    intro y hy
    exact hWeq ▸ ⟨hy.1, hy.2⟩
  have hgL2 := (memScalarL2_of_memScalarLInfOn_of_subset hWQ hg).const_mul nu⁻¹
  have hGL2 : MemVectorL2 W (fun y => nu⁻¹ • G y) :=
    ((hG.mono_measure (Measure.restrict_mono hWQ le_rfl)).mono_exponent
      (by exact le_top : (2 : ℝ≥0∞) ≤ ⊤)).const_smul nu⁻¹
  have hgB : ∀ᵐ y ∂volume.restrict W, |nu⁻¹ * g y| ≤ nu⁻¹ * M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hgM] with y hy
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn.le)
  have hGB : ∀ᵐ y ∂volume.restrict W, euclideanNorm (nu⁻¹ • G y) ≤ nu⁻¹ * N := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hGN] with y hy
    rw [euclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn.le)
  have hEll := isEllipticFieldOn_normalizedFrozenCoeff hWopen.measurableSet hn
    (fun y => killed_viscous_symmPart (hk y) nu) hc'
    (hWQ.trans (axisCube_subset_closureSet z L)) x hδ hbound
  have hflux : MemVectorL2 W (fun y => matVecMul (aF y) (uW.grad y)) :=
    memVectorL2_matVecMul_of_isEllipticFieldOn hEll uW.grad_memVectorL2
  have hweakPlus (φ : H10Function W) :
      (∫ y in W, vecDot (matVecMul (aF y) (uW.grad y) + nu⁻¹ • G y) (φ.grad y)) =
        ∫ y in W, (nu⁻¹ * g y) * φ.toFun y := by
    simp only [vecDot_add_left]
    rw [integral_add (integrableOn_vecDot_of_memVectorL2 hflux φ.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 hGL2 φ.grad_memVectorL2)]
    exact eq_sub_iff_add_eq.mp (hweak φ)
  obtain ⟨w, b, q, P, hb, hbc, hqL2, hqM, hwFlux, hPL2, hPN, hw, hval, hodd, -⟩ :=
    killed_oddReflection_with_divergence hR hs
      (mul_nonneg (inv_nonneg.mpr hn.le) hM) (mul_nonneg (inv_nonneg.mpr hn.le) hN)
      (measurable_normalizedFrozenCoeff ha x) hcontrast uW htrace hgL2 hgB
      (memLp_pi_iff.1 hflux) (memLp_pi_iff.1 hGL2) hGB hweakPlus S (Finset.Subset.rfl)
  have hset : partialReflectedBallSector x R S sigma S = euclideanBall x R :=
    partialReflectedBallSector_self x R S sigma
  let v := h1FunctionOfSetEq hset w
  have hbc' : CoefficientIdentityDistanceLE (euclideanBall x R) b δ := by rwa [hset] at hbc
  have hPL2' : MemVectorL2 (euclideanBall x R) P :=
    memLp_pi_iff.2 fun j => (hPL2 j).restrict _
  have hwFlux' : MemVectorL2 (euclideanBall x R) (fun y => matVecMul (b y) (v.grad y)) := by
    simp only [v, h1FunctionOfSetEq_grad]
    rw [← hset]
    exact memLp_pi_iff.2 hwFlux
  have hw' (φ : H10Function (euclideanBall x R)) :
      (∫ y in euclideanBall x R, vecDot (matVecMul (b y) (v.grad y) + P y) (φ.grad y)) =
        ∫ y in euclideanBall x R, q y * φ.toFun y := by
    exact killed_flux_equation_reindex hset hw φ
  have hvweak : IsMatrixDivFormWeakSolutionZerothOrderOn b (euclideanBall x R) v q P := by
    intro φ
    have h := hw' φ
    simp only [vecDot_add_left] at h
    rw [integral_add (integrableOn_vecDot_of_memVectorL2 hwFlux' φ.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 hPL2' φ.grad_memVectorL2)] at h
    exact eq_sub_iff_add_eq.mpr h
  have hscale : (2 : ℝ) ^ S.card * nu⁻¹ ≤ J := by
    have hp : (2 : ℝ) ^ S.card ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num)
      ((Finset.card_le_univ S).trans_eq (Fintype.card_fin d))
    exact mul_le_mul hp (inv_anti₀ hm hnu) (by positivity) (by positivity)
  have hqM' : ∀ᵐ y ∂volume.restrict (euclideanBall x R), |q y| ≤ J * M := by
    filter_upwards [ae_restrict_of_ae hqM] with y hy
    exact hy.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hscale hM)
  have hPN' : ∀ᵐ y ∂volume.restrict (euclideanBall x R), euclideanNorm (P y) ≤ J * N := by
    filter_upwards [ae_restrict_of_ae hPN] with y hy
    exact hy.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hscale hN)
  obtain ⟨V, hVc, hVae, hVH⟩ := hSchauder x
    (mul_nonneg hJ hM) (mul_nonneg hJ hN) hb hbc' hvweak
    (hqL2.restrict _).aestronglyMeasurable
    (memHilbertVectorL2_hilbertifyVecField hPL2').aestronglyMeasurable hqM' hPN'
  have hv (y : Vec d) (hy : y ∈ W) : v.toFun y = u.toH1Function.toFun y := by
    rw [h1FunctionOfSetEq_toFun]
    exact hval y hy
  have hvodd (i : Fin d) (hi : i ∈ S) (y : Vec d) :
      v.toFun (coordFaceReflection (x i) i y) = -v.toFun y := by
    simpa only [v, h1FunctionOfSetEq_toFun] using hodd i hi y
  have hgrad := killed_reflected_gradient_norm hs hWQ u.toH1Function v hv hvodd
  have hglobalAE : ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∈ euclideanBall x R → V y = v.toFun y :=
    (ae_restrict_iff' (isOpen_euclideanBall x R).measurableSet).1 hVae
  have hhalfSub : euclideanBall x (R / 2) ⊆ euclideanBall x R :=
    euclideanBall_subset_euclideanBall (by positivity) (by linarith only [hR])
  have hoddV : ∀ j ∈ S, ∀ y ∈ euclideanBall x (R / 2),
      V (coordFaceReflection (x j) j y) = -V y := by
    intro j hj
    have hballSymm := mem_euclideanBall_coordFaceReflection_center_iff x (R / 2) j
    have hmaps : Set.MapsTo (coordFaceReflection (x j) j)
        (euclideanBall x (R / 2)) (euclideanBall x (R / 2)) := by
      intro y hy
      exact (hballSymm y).2 hy
    have hcont2 : ContinuousOn (fun y => -V (coordFaceReflection (x j) j y))
        (euclideanBall x (R / 2)) :=
      (hVc.comp (continuous_coordFaceReflection (x j) j).continuousOn hmaps).neg
    have hreflAE : ∀ᵐ y ∂(volume : Measure (Vec d)),
        coordFaceReflection (x j) j y ∈ euclideanBall x R →
          V (coordFaceReflection (x j) j y) =
            v.toFun (coordFaceReflection (x j) j y) :=
      (measurePreserving_coordFaceReflection (x j) j).quasiMeasurePreserving.ae
        hglobalAE
    have hae : (fun y => V (coordFaceReflection (x j) j y))
        =ᵐ[volume.restrict (euclideanBall x (R / 2))] fun y => -V y := by
      filter_upwards [ae_restrict_mem (isOpen_euclideanBall x (R / 2)).measurableSet,
        ae_restrict_of_ae hglobalAE, ae_restrict_of_ae hreflAE]
        with y hy hyval hyrefl
      have hyR : y ∈ euclideanBall x R := hhalfSub hy
      have hryhalf : coordFaceReflection (x j) j y ∈ euclideanBall x (R / 2) :=
        hmaps hy
      rw [hyrefl (hhalfSub hryhalf), hvodd j hj y, hyval hyR]
    have heqOn := eqOn_of_continuousOn_of_ae_eq (isOpen_euclideanBall x (R / 2))
      (hVc.comp (continuous_coordFaceReflection (x j) j).continuousOn hmaps)
      (hVc.neg) hae
    intro y hy
    exact heqOn hy
  refine ⟨V, hVc, ?_, ?_, ?_⟩
  · have hsetsub : euclideanBall x (R / 2) ∩ axisCube z L ⊆ W :=
      fun y hy => hWeq ▸ ⟨hhalfSub hy.1, hy.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hy => hhalfSub hy.1) hVae,
      ae_restrict_mem ((isOpen_euclideanBall x (R / 2)).inter (isOpen_axisCube z L)).measurableSet]
      with y hy hyset
    exact hy.trans (hv y (hsetsub hyset))
  · intro y hy hyC hyQ
    have hex : ∃ i : Fin d, y i = z i ∨ y i = z i + L := by
      by_contra hcon
      push Not at hcon
      refine hyQ (mem_axisCube_iff.2 fun i => ⟨?_, ?_⟩)
      · exact lt_of_le_of_ne (hyC i).1 (Ne.symm (hcon i).1)
      · exact lt_of_le_of_ne (hyC i).2 (hcon i).2
    obtain ⟨i, hi⟩ := hex
    have hcoord : |y i - x i| < R / 2 := by
      have hball := Homogenization.euclideanBall_subset_metricBall (by positivity) hy
      have hpi : dist (y i) (x i) ≤ dist y x := dist_le_pi_dist y x i
      have hlt : dist y x < R / 2 := hball
      rw [Real.dist_eq] at hpi
      linarith only [hpi, hlt]
    have hxi : y i = x i := by
      rcases hi with hlow | hhigh
      · by_cases hxlow : x i = z i
        · rw [hlow, hxlow]
        · have hcl := hclear.1 i hxlow
          rw [hlow] at hcoord
          rw [abs_lt] at hcoord
          linarith only [hcl, hcoord.1, hR]
      · by_cases hxhigh : x i = z i + L
        · rw [hhigh, hxhigh]
        · have hcl := hclear.2 i hxhigh
          rw [hhigh] at hcoord
          rw [abs_lt] at hcoord
          linarith only [hcl, hcoord.2, hR]
    have hiS : i ∈ S := by
      change i ∈ axisCubeFaceSet z L x
      rw [mem_axisCubeFaceSet_iff, ← hxi]
      exact hi
    have hfix : coordFaceReflection (x i) i y = y :=
      coordFaceReflection_eq_self hxi
    have hodd := hoddV i hiS y hy
    rw [hfix] at hodd
    linarith only [hodd]

  · intro y hy y' hy'
    refine (hVH y hy y' hy').trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (euclideanNorm_nonneg _) _))
    rw [mul_assoc B (E + J), killed_vectorLpSize_grad]
    apply mul_le_mul_of_nonneg_left _ hB
    have hgrad' : ‖v.gradToHilbertVectorL2‖ ≤ E * ‖u.gradToHilbertVectorL2‖ := hgrad
    refine (add_le_add (add_le_add hgrad' (le_refl (J * M))) (le_refl (J * N))).trans ?_
    have hU := norm_nonneg u.toH1Function.gradToHilbertVectorL2
    nlinarith only [mul_nonneg hE hM, mul_nonneg hE hN, mul_nonneg hJ hU]

end SpontaneousStochasticity.Resolvent
