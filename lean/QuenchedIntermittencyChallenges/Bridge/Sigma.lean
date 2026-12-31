module
public import QuenchedIntermittencyChallenges.Bridge.SharedDefs
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Exports.MatrixOperatorNormP3
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Exports.LagrangianP2Reg

/-! # The effective diffusivity -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)
open Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book

variable {d : ℕ} {P : Measure (Env d)} {γ cstar ν : ℝ}

/-- At every scale in the normalized tail, the response is integrable under the original
cutoff law. Its integral is the quadratic polynomial of the original annealed block. -/
private theorem cutoffResponse [NeZero d] (M : ABKModel d) (m : ℤ)
    (n : ℕ) (p q : Vec d) :
    let k := cutoffNormalizationDepth d m
    let P := coefficientCutoffLaw M m
    let Q := originCube d ((k + n : ℕ) : ℤ)
    let B := Ch04.annealedBlockMatrixAtScale P ((k + n : ℕ) : ℤ)
    Integrable (Ch04.restrictionResponseJObservableCubeSet Q p q) P ∧
      (∫ a, Ch04.restrictionResponseJObservableCubeSet Q p q a ∂P) =
        (1 / 2 : ℝ) * vecDot q (matVecMul B.lowerRight q) - vecDot p q -
          vecDot q (matVecMul B.lowerLeft p) +
          (1 / 2 : ℝ) * vecDot p (matVecMul B.upperLeft p) := by
  let k := cutoffNormalizationDepth d m
  let hP := coefficientCutoffLaw_lawCarrier M m
  let hS := cutoffNormalization_structuralLaw M m
  have hBlock := Ch05.Section52.originBlockIntegrableAtScale_from_P4
    (hP.scaleNormalized k) hS (cutoffNormalization_quantitativeCoarseGrainedEllipticity M m) n
  let X := Ch04.restrictionResponseJObservableCubeSet (originCube d (n : ℤ)) p q
  have hX : Integrable X (Ch04.restrictionScaleNormalizedLaw k (coefficientCutoffLaw M m)) :=
    (hP.scaleNormalized k).integrable_restrictionResponseJObservableCubeSet_of_integrable_coarseFullBlockMatrixAtCube
      _ p q hBlock
  have hshift : (fun a ↦ X (dilateReg (-(k : ℤ)) a)) =ᵐ[coefficientCutoffLaw M m]
      Ch04.restrictionResponseJObservableCubeSet (originCube d ((k + n : ℕ) : ℤ)) p q := by
    filter_upwards [hP.ae_locallyUniformlyEllipticField] with a ha
    rw [← Ch04.rescaleReg_eq_dilateReg_neg_nat k]
    exact Ch04.restrictionResponseJObservableCubeSet_originCube_rescaleCoeffField_of_aelocallyUniformlyElliptic
      ha k n p q
  refine ⟨((Ch04.integrable_restrictionScaleNormalizedLaw_iff k hX.1).mp hX).congr hshift, ?_⟩
  have hformula :=
    (hP.scaleNormalized k).integral_restrictionResponseJObservableCubeSet_eq_quadratic_annealedBlockMatrix
      (originCube d (n : ℤ)) p q hBlock
  change (∫ a, X a ∂Ch04.restrictionScaleNormalizedLaw k (coefficientCutoffLaw M m)) = _ at hformula
  rw [Ch04.integral_restrictionScaleNormalizedLaw k X hX.1, integral_congr_ae hshift] at hformula
  let B := Ch04.annealedBlockMatrixAtScale
    (Ch04.restrictionScaleNormalizedLaw k (coefficientCutoffLaw M m)) n
  change _ = (1 / 2 : ℝ) * vecDot q (matVecMul B.lowerRight q) - vecDot p q -
    vecDot q (matVecMul B.lowerLeft p) +
    (1 / 2 : ℝ) * vecDot p (matVecMul B.upperLeft p) at hformula
  unfold B at hformula
  rwa [Ch04.annealedBlockMatrixAtScale_restrictionScaleNormalizedLaw hP k n] at hformula

private theorem cutoffResponse_tendsto [NeZero d] (M : ABKModel d) (m : ℤ) (p : Vec d) :
    let k := cutoffNormalizationDepth d m
    let s := AnomalousScaling.sigmaBar M m
    Tendsto (fun n : ℕ ↦ ∫⁻ a, ENNReal.ofReal
      (Ch04.restrictionResponseJObservableCubeSet (originCube d ((k + n : ℕ) : ℤ))
        p (s • p) a) ∂coefficientCutoffLaw M m) atTop (𝓝 0) := by
  let k := cutoffNormalizationDepth d m
  let s := AnomalousScaling.sigmaBar M m
  let q := s • p
  let B (n : ℕ) := toFullBlockMat (Ch04.annealedBlockMatrixAtScale
    (coefficientCutoffLaw M m) ((k + n : ℕ) : ℤ))
  let D := Ch02.blockDiag (s • (1 : Mat d)) (s⁻¹ • (1 : Mat d))
  have hs : 0 < s := (Algsuperdiff.Section3.Annealed.sigmaBar_characterization M m).1
  have hB : Tendsto B atTop (𝓝 (toFullBlockMat D)) := by
    have h := (Algsuperdiff.Section3.Annealed.sigmaBar_characterization M m).2.1
    have ht : Tendsto (fun n : ℕ ↦ n + k) atTop atTop := tendsto_add_atTop_nat k
    refine (h.comp ht).congr fun n ↦ ?_
    change toFullBlockMat (Ch04.annealedBlockMatrixAtScale _ ((n + k : ℕ) : ℤ)) = B n
    exact congrArg (fun j : ℕ ↦ toFullBlockMat (Ch04.annealedBlockMatrixAtScale
      (coefficientCutoffLaw M m) (j : ℤ))) (Nat.add_comm n k)
  let F (A : FullBlockMat d) : ℝ :=
    (1 / 2 : ℝ) * vecDot q (matVecMul (fun i j ↦ A (.inr i) (.inr j)) q) -
      vecDot p q - vecDot q (matVecMul (fun i j ↦ A (.inr i) (.inl j)) p) +
      (1 / 2 : ℝ) * vecDot p (matVecMul (fun i j ↦ A (.inl i) (.inl j)) p)
  have hF : Continuous F := by
    unfold F vecDot matVecMul
    fun_prop
  have hzero : F (toFullBlockMat D) = 0 := by
    simp only [F, toFullBlockMat, D, Ch02.blockDiag, matVecMul_scalarMatrix,
      Matrix.zero_apply, q, vecDot_smul_left, vecDot_smul_right]
    rw [show (fun _ _ : Fin d ↦ (0 : ℝ)) = (0 : Mat d) from rfl,
      show matVecMul (0 : Mat d) p = 0 from Matrix.zero_mulVec p, vecDot_zero_right]
    field_simp [hs.ne']
    ring
  have hlimit : Tendsto (fun n ↦ F (B n)) atTop (𝓝 0) :=
    hzero ▸ hF.continuousAt.tendsto.comp hB
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlimit
  rw [ENNReal.ofReal_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  have h := cutoffResponse M m n p q
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (ae_of_all _ (Ch04.restrictionResponseJObservableCubeSet_nonneg _ _ _)), h.2]
  rfl

open DivergenceFormProcess.Form
open Algsuperdiff.Section4.Provider.ExcessDecay (integral_grad_coord_h10_eq_zero)

private theorem vnorm_sq (ξ : Vec d) : vnorm ξ ^ 2 = vecNormSq ξ := by
  rw [vnorm, EuclideanSpace.norm_sq_eq]
  simp [vecNormSq, vecDot, sq]

/-- Test the response with a scalar multiple of the Dirichlet solution. -/
private theorem testResponse [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (m l : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) (hξ : vnorm ξ = 1)
    {lam Lam : ℝ}
    (hEll : IsEllipticFieldOn lam Lam (openCubeSet (originCube d l))
      (AnomalousScaling.coeffField ν m ω))
    (s t : ℝ) :
    let U := openCubeSet (originCube d l)
    let a := AnomalousScaling.coeffField ν m ω
    let E := volumeAverage U (fun x ↦ ν * vnorm ((solution U a ξ).2 x) ^ 2)
    (-(t ^ 2 / 2) * E + t * (s - E)) ≤
      Ch04.restrictionResponseJObservableCubeSet (originCube d l) ξ (s • ξ) a := by
  let U := openCubeSet (originCube d l)
  let a := AnomalousScaling.coeffField ν m ω
  let G := (solution U a ξ).2
  have hdom := isOpenBoundedConvexDomain_openCubeSet (originCube d l)
  have hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := by
    simpa only [U, ← AnomalousScaling.cube_zero_eq] using AnomalousScaling.cube_isDomain (0 : Vec d) l
  let : IsFiniteMeasure (volumeMeasureOn U) := hdom.isFiniteMeasure_restrict_volume
  have ha := AnomalousScaling.coeffField_isUniformlyElliptic hν m ω hU.2.1
  have hsol := isSolution_solution hU ha ξ
  obtain ⟨z, _, hz⟩ := (isH10_iff hU.1).mp hsol.1
  let w := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ +
    z.toH1Function
  have hw : w.grad = G := by
    funext x
    rw [H1Function.add_grad]
    dsimp only
    rw [H1Function.affineOnIsSobolevRegularDomain_grad]
    have h := congrFun hz x
    change z.toH1Function.grad x = G x - ξ at h
    rw [h]
    abel
  have hG := (IsSolution.ae_eq hU ha hsol).2
  have hweak (v : H10Function U) :
      ∫ x in U, vecDot (matVecMul (a x) (G x)) (v.toH1Function.grad x) = 0 := by
    have H := (AnomalousScaling.eq_solution_iff U hU a ha ξ 0 _).1 rfl
      (ZeroTraceSobolev.ofH10Function v)
    rw [ZeroTraceSobolev.gradient_ofH10Function] at H
    have hv : hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2
        =ᵐ[volume.restrict U] v.toH1Function.grad := by
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
        v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
      rw [hx, hy]
      rfl
    have hzero : (∫ x in U, vecDot ((0 : VectorL2 U) x)
        (hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2 x)) = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict U)] with x hx
        rw [show (0 : VectorL2 U) x = 0 from hx, vecDot_zero_left]
        rfl)
    rw [hzero, neg_zero] at H
    refine (integral_congr_ae ?_).trans H
    filter_upwards [hG, hv] with x hx hy
    change G x = _ at hx
    rw [hx, hy]
    rfl
  let u : AHarmonicFunction a U := ⟨w, w.isPotentialOn, fun v ↦ by
    rw [hw]
    exact hweak v⟩
  let F : Vec d → Vec d := fun x ↦ matVecMul (a x) (G x)
  have hGL : MemVectorL2 U G := hw ▸ w.grad_memVectorL2
  have hFL : MemVectorL2 U F := AnomalousScaling.compare_memVectorL2_flux ha hGL
  have hξL : MemVectorL2 U (fun _ ↦ ξ) := memLp_const _
  have henergy : ∀ x, vecDot (G x) (F x) = ν * vnorm (G x) ^ 2 := fun x ↦ by
    rw [vnorm_sq, AnomalousScaling.vecDot_matVecMul_of_add_swap
      (AnomalousScaling.coeffField_add_swap ν m ω x)]
  have hflux : volumeAverage U (fun x ↦ vecDot ξ (F x)) =
      volumeAverage U (fun x ↦ vecDot (G x) (F x)) := by
    have hzpair : (∫ x in U, vecDot (G x) (F x) - vecDot ξ (F x)) = 0 := by
      refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (hweak z)
      rw [congrFun hz x, vecDot_comm (F x)]
      exact (sub_dotProduct _ _ _).symm
    rw [integral_sub (integrableOn_vecDot_of_memVectorL2 hGL hFL)
      (integrableOn_vecDot_of_memVectorL2 hξL hFL)] at hzpair
    unfold volumeAverage
    rw [sub_eq_zero.mp hzpair]
  have hmean : volumeAverage U (fun x ↦ vecDot ξ (G x)) = 1 := by
    have hpair : ∀ x, vecDot ξ (G x) = vecDot ξ ξ + vecDot ξ (z.toH1Function.grad x) := by
      intro x
      rw [← congrFun hw x, H1Function.add_grad]
      dsimp only
      rw [H1Function.affineOnIsSobolevRegularDomain_grad]
      exact dotProduct_add _ _ _
    have hz0 : (∫ x in U, vecDot ξ (z.toH1Function.grad x)) = 0 := by
      unfold vecDot
      rw [integral_finsetSum]
      · exact Finset.sum_eq_zero fun i _ ↦ by
          rw [integral_const_mul, integral_grad_coord_h10_eq_zero, mul_zero]
      · exact fun i _ ↦ ((z.toH1Function.gradMemL2 i).integrable one_le_two).const_mul _
    have hconst : vecDot ξ ξ = 1 := by
      change vecNormSq ξ = 1
      rw [← vnorm_sq, hξ, one_pow]
    simp_rw [hpair, hconst]
    unfold volumeAverage
    rw [integral_add (integrable_const _) (integrableOn_vecDot_of_memVectorL2
      hξL z.toH1Function.grad_memVectorL2), hz0, add_zero]
    exact volumeAverage_const (volume_openCubeSet_originCube_toReal_pos l).ne'
  obtain ⟨v⟩ := ScalarCanonicalMaximizer.nonempty_of_isOpenBoundedConvexDomain
    hU.2.2 hdom hEll ξ (s • ξ)
  have hv := responseJValueSet_bddAbove_of_isResponseMaximizer U ξ (s • ξ) a v.isResponseMaximizer
  change _ ≤ Ch04.restrictionResponseJObservableCubeSet (originCube d l) ξ (s • ξ) a
  rw [Ch04.restrictionResponseJObservableCubeSet_apply, ResponseJ_cubeSet_originCube_eq_openCubeSet]
  have htest : volumeAverage U (scalarResponseIntegrand U a ξ (s • ξ) (t • u)) ≤
      ResponseJ U ξ (s • ξ) a := le_csSup hv ⟨t • u, rfl⟩
  refine le_trans (le_of_eq ?_) htest
  have hsplit : ∀ x, scalarResponseIntegrand U a ξ (s • ξ) (t • u) x =
      -(t ^ 2 / 2) * vecDot (G x) (F x) - t * vecDot ξ (F x) + (t * s) * vecDot ξ (G x) := by
    intro x
    have hgrad : (t • u).toH1.grad x = t • G x := by
      change t • w.grad x = _
      rw [hw]
    simp only [scalarResponseIntegrand, hgrad, vecDot_matVecMul_symmPart, matVecMul_smul,
      vecDot_smul_left, vecDot_smul_right, F]
    ring
  rw [show scalarResponseIntegrand U a ξ (s • ξ) (t • u) = _ from funext hsplit]
  have hE := integrableOn_vecDot_of_memVectorL2 hGL hFL
  have hF := integrableOn_vecDot_of_memVectorL2 hξL hFL
  have hM := integrableOn_vecDot_of_memVectorL2 hξL hGL
  have havg : volumeAverage U (fun x ↦ -(t ^ 2 / 2) * vecDot (G x) (F x) -
      t * vecDot ξ (F x) + (t * s) * vecDot ξ (G x)) =
      -(t ^ 2 / 2) * volumeAverage U (fun x ↦ vecDot (G x) (F x)) -
        t * volumeAverage U (fun x ↦ vecDot ξ (F x)) +
        (t * s) * volumeAverage U (fun x ↦ vecDot ξ (G x)) := by
    unfold volumeAverage
    have hsplitInt := integral_add ((hE.const_mul (-(t ^ 2 / 2))).sub (hF.const_mul t))
      (hM.const_mul (t * s))
    change (∫ x in U, -(t ^ 2 / 2) * vecDot (G x) (F x) - t * vecDot ξ (F x) +
      (t * s) * vecDot ξ (G x)) = _ at hsplitInt
    simp only [Pi.sub_apply] at hsplitInt
    have hsubInt := integral_sub (hE.const_mul (-(t ^ 2 / 2))) (hF.const_mul t)
    rw [hsplitInt, hsubInt]
    simp only [integral_const_mul]
    ring
  change -(t ^ 2 / 2) * volumeAverage U (fun x ↦ ν * vnorm (G x) ^ 2) +
    t * (s - volumeAverage U (fun x ↦ ν * vnorm (G x) ^ 2)) = _
  rw [havg, hflux, hmean, show (fun x ↦ ν * vnorm (G x) ^ 2) = _ from funext fun x ↦
    (henergy x).symm]
  ring

private theorem map_coeffField (M : ABKModel d) (m : ℤ) :
    M.P.toMeasure.map (AnomalousScaling.coeffField M.nu m) = coefficientCutoffLaw M m := by
  rw [← map_cutoffSampleLaw_val M, Measure.map_map
    (AnomalousScaling.measurable_coeffField M.nu m) measurable_subtype_coe, coefficientCutoffLaw_eq_map]
  congr 1
  funext ω
  exact dite_eq_left ω.property

/-- Squeeze the mean energy by integrating the response bounds. Only the response
must be measurable because it is the summand used to split each lower integral. -/
private theorem tendsto_mean_energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E J : ℕ → Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hJ : ∀ n, AEMeasurable (J n) P)
    (hJlim : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (J n ω) ∂P) atTop (𝓝 0))
    (h : ∀ n, ∀ᵐ ω ∂P, 0 ≤ E n ω ∧ 0 ≤ J n ω ∧
      ∀ t : ℝ, -(t ^ 2 / 2) * E n ω + t * (s - E n ω) ≤ J n ω) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (E n ω) ∂P) atTop (𝓝 (ENNReal.ofReal s)) := by
  let e (n : ℕ) := ∫⁻ ω, ENNReal.ofReal (E n ω) ∂P
  let j (n : ℕ) := ∫⁻ ω, ENNReal.ofReal (J n ω) ∂P
  have hb (t : ℝ) (ht : 0 < t) (n : ℕ) :
      ENNReal.ofReal (s - t * s) - ENNReal.ofReal (t + t⁻¹) * j n ≤ e n ∧
      e n ≤ ENNReal.ofReal (s + t * s) + ENNReal.ofReal (t + t⁻¹) * j n := by
    let C := t + t⁻¹
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hSe : ∀ᵐ ω ∂P, s - t * s ≤ E n ω + C * J n ω ∧
        E n ω ≤ s + t * s + C * J n ω ∧ 0 ≤ E n ω ∧ 0 ≤ J n ω := by
      filter_upwards [h n] with ω ⟨he, hj, htest⟩
      have hE : E n ω ≤ 2 * (s + J n ω) := by linarith only [htest (-1)]
      have hmul := mul_le_mul_of_nonneg_left hE (show 0 ≤ t / 2 by positivity)
      have hdiv : (J n ω + t ^ 2 / 2 * E n ω) / t =
          J n ω / t + t / 2 * E n ω := by field_simp
      have hplus : s - E n ω ≤ J n ω / t + t / 2 * E n ω := by
        rw [← hdiv, le_div_iff₀ ht]
        linarith only [htest t]
      have hminus : E n ω - s ≤ J n ω / t + t / 2 * E n ω := by
        rw [← hdiv, le_div_iff₀ ht]
        linarith only [htest (-t)]
      rw [div_eq_mul_inv, mul_comm (J n ω)] at hplus hminus
      dsimp [C]
      constructor
      · nlinarith only [hplus, hmul]
      · exact ⟨by nlinarith only [hminus, hmul], he, hj⟩
    let g (ω : Ω) := ENNReal.ofReal C * ENNReal.ofReal (J n ω)
    have hg : AEMeasurable g P := aemeasurable_const.mul (hJ n).ennreal_ofReal
    have hgl : (∫⁻ ω, g ω ∂P) = ENNReal.ofReal C * j n :=
      lintegral_const_mul'' _ (hJ n).ennreal_ofReal
    have hlow : ENNReal.ofReal (s - t * s) ≤ e n + ENNReal.ofReal C * j n := by
      calc
        _ = ∫⁻ _ : Ω, ENNReal.ofReal (s - t * s) ∂P := by simp
        _ ≤ ∫⁻ ω, ENNReal.ofReal (E n ω) + g ω ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hSe] with ω ⟨he, _, he0, hj0⟩
          simpa only [g, ← ENNReal.ofReal_mul hC,
            ← ENNReal.ofReal_add he0 (mul_nonneg hC hj0)] using ENNReal.ofReal_le_ofReal he
        _ = _ := by rw [lintegral_add_right' _ hg, hgl]
    refine ⟨tsub_le_iff_right.mpr hlow, ?_⟩
    calc
      e n ≤ ∫⁻ ω, ENNReal.ofReal (s + t * s) + g ω ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hSe] with ω ⟨_, he, _, hj0⟩
        simpa only [g, ← ENNReal.ofReal_mul hC,
          ← ENNReal.ofReal_add (show 0 ≤ s + t * s by positivity) (mul_nonneg hC hj0)]
          using ENNReal.ofReal_le_ofReal he
      _ = _ := by rw [lintegral_add_right' _ hg, lintegral_const, measure_univ, mul_one, hgl]
  have hsmall (sign : ℝ) : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (s + sign * (t * s)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal s)) := by
    have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (s + sign * (t * s)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := hcont.continuousAt (x := (0 : ℝ))
    simpa only [ContinuousAt, zero_mul, mul_zero, add_zero] using h.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb' ↦ ?_⟩
  · have key := (tendsto_order.1 (hsmall (-1))).1 a ha
    obtain ⟨t, ht, hta⟩ := (eventually_mem_nhdsWithin.and key).exists
    have hta' : a < ENNReal.ofReal (s - t * s) := by simpa only [neg_one_mul, sub_eq_add_neg] using hta
    have hvan : Tendsto (fun n ↦ ENNReal.ofReal (t + t⁻¹) * j n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
        hJlim (Or.inr ENNReal.ofReal_ne_top)
    have hlim := (ENNReal.tendsto_sub (Or.inl ENNReal.ofReal_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds hvan : Tendsto
        (fun n ↦ (ENNReal.ofReal (s - t * s), ENNReal.ofReal (t + t⁻¹) * j n))
        atTop (𝓝 (ENNReal.ofReal (s - t * s), (0 : ℝ≥0∞))))
    rw [tsub_zero] at hlim
    exact ((tendsto_order.1 hlim).1 a hta').mono fun n hn ↦ hn.trans_le (hb t ht n).1
  · have key := (tendsto_order.1 (hsmall 1)).2 b hb'
    obtain ⟨t, ht, htb⟩ := (eventually_mem_nhdsWithin.and key).exists
    have htb' : ENNReal.ofReal (s + t * s) < b := by simpa only [one_mul] using htb
    have hvan : Tendsto (fun n ↦ ENNReal.ofReal (t + t⁻¹) * j n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
        hJlim (Or.inr ENNReal.ofReal_ne_top)
    have hlim := tendsto_const_nhds (x := ENNReal.ofReal (s + t * s)) |>.add hvan
    rw [add_zero] at hlim
    exact ((tendsto_order.1 hlim).2 b htb').mono fun n hn ↦ (hb t ht n).2.trans_lt hn

section
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

theorem isEffectiveDiffusivity_sigmaBar (m : ℤ) :
    IsEffectiveDiffusivity P ν m (AnomalousScaling.sigmaBar (toModel hd hγ hc hν hP) m) := by
  let : NeZero d := ⟨by omega⟩
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let M := toModel hd hγ hc hν hP
  let s := AnomalousScaling.sigmaBar M m
  have hs : 0 < s := (Algsuperdiff.Section3.Annealed.sigmaBar_characterization M m).1
  refine ⟨hs, fun ξ hξ ↦ ?_⟩
  let k := cutoffNormalizationDepth d m
  let Q (n : ℕ) := originCube d ((k + n : ℕ) : ℤ)
  let A (ω : Env d) := AnomalousScaling.coeffField ν m (envEquiv ω)
  let R (n : ℕ) := Ch04.restrictionResponseJObservableCubeSet (Q n) ξ (s • ξ)
  let E (n : ℕ) (ω : Env d) :=
    ⨍ x in cube 0 ((k + n : ℕ) : ℤ), ν * vnorm
      ((solution (cube 0 ((k + n : ℕ) : ℤ)) (coeffField ν m ω) ξ).2 x) ^ 2
  have hA : Measurable A :=
    (AnomalousScaling.measurable_coeffField ν m).comp envEquiv.measurable
  have hmap : P.map A = coefficientCutoffLaw M m := by
    change P.map (AnomalousScaling.coeffField ν m ∘ envEquiv) = _
    rw [← Measure.map_map (AnomalousScaling.measurable_coeffField ν m) envEquiv.measurable]
    exact map_coeffField M m
  have hR (n : ℕ) : AEMeasurable (R n) (coefficientCutoffLaw M m) :=
    (cutoffResponse M m n ξ (s • ξ)).1.aemeasurable
  have hRJ (n : ℕ) : AEMeasurable (R n) (P.map A) := hmap ▸ hR n
  have hJlim : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (R n (A ω)) ∂P) atTop (𝓝 0) := by
    refine (cutoffResponse_tendsto M m ξ).congr fun n ↦ ?_
    change (∫⁻ a, ENNReal.ofReal (R n a) ∂coefficientCutoffLaw M m) = _
    rw [← hmap, lintegral_map' (hRJ n).ennreal_ofReal hA.aemeasurable]
  have hE := tendsto_mean_energy hs (fun n ↦ (hRJ n).comp_measurable hA) hJlim
    (E := E) (fun n ↦ ?_)
  · change Tendsto (fun L : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
      (⨍ x in cube 0 L, ν * vnorm ((solution (cube 0 L) (coeffField ν m ω) ξ).2 x) ^ 2)
        ∂P) atTop (𝓝 (ENNReal.ofReal s))
    apply (tendsto_add_atTop_iff_nat k).mp
    simpa only [Nat.add_comm k, E] using hE
  · filter_upwards [ae_coeffField hd hγ hc hP,
      ae_of_lib hd hγ hc hν hP (ae_lowerTailGood M)] with ω hω hgood
    have hcA : A ω = coefficientCutoff M.nu m ⟨envEquiv ω, hgood⟩ := dite_eq_left hgood
    have hEll := isEllipticFieldOn_coefficientCutoff_cube M m ⟨envEquiv ω, hgood⟩ (Q n)
    rw [← hcA] at hEll
    have hfield : (A ω : Vec d → Mat d) = coeffField ν m ω := funext (hω ν m)
    have henergy : E n ω = volumeAverage (openCubeSet (Q n))
        (fun x ↦ ν * vnorm ((solution (openCubeSet (Q n)) (A ω) ξ).2 x) ^ 2) := by
      unfold E
      rw [cube_eq, AnomalousScaling.cube_zero_eq, setAverage_eq]
      rw [hfield]
      rfl
    have hE0 : 0 ≤ E n ω := by
      unfold E
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (measureReal_nonneg)) (integral_nonneg fun _ ↦ by positivity)
    refine ⟨hE0, Ch04.restrictionResponseJObservableCubeSet_nonneg _ _ _ _, fun t ↦ ?_⟩
    rw [henergy]
    exact testResponse hν m _ (envEquiv ω) ξ hξ hEll s t

theorem effectiveDiffusivity_eq (m : ℤ) : effectiveDiffusivity P ν m =
    AnomalousScaling.sigmaBar (toModel hd hγ hc hν hP) m := by
  let : NeZero d := ⟨by omega⟩
  let ξ : Vec d := Pi.single 0 1
  have hξ : vnorm ξ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change vnorm ξ ^ 2 = 1 ^ 2
    rw [vnorm_sq]
    simp [ξ, vecNormSq, vecDot, Pi.single_apply]
  have hlib := isEffectiveDiffusivity_sigmaBar hd hγ hc hν hP m
  have hcompact : IsEffectiveDiffusivity P ν m (effectiveDiffusivity P ν m) :=
    Classical.epsilon_spec ⟨_, hlib⟩
  have h := congrArg ENNReal.toReal (tendsto_nhds_unique (hcompact.2 ξ hξ) (hlib.2 ξ hξ))
  rwa [ENNReal.toReal_ofReal hcompact.1.le, ENNReal.toReal_ofReal hlib.1.le] at h

end

end Bridge

end
end IntermittencyChallenge
end
