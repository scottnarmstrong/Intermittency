module

public import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.Fresh.Cov.Gradient
public import AnomalousScaling.Model.Core.Cells
import AnomalousScaling.Prelim.HomogDet.Transport
import Algsuperdiff.Section3.Provider.Corrector.ShellSumConsumerTransport
public import Algsuperdiff.Section3.Provider.Corrector.Realization
public import Algsuperdiff.Section3.Provider.Corrector.ValuePathTransport
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Algsuperdiff.Section3.Provider.Corrector.ShellSumEnergyDisplay
import Algsuperdiff.Section3.Provider.Corrector.ShellSumLayerCarrier
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CorrectorMeasurableForcing
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.FreshShellExistence
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.FreshShellUniqueness
import Homogenization.Deterministic.HomogenizationBlackBoxes.DualityPositiveBridge

/-!
# Normalization of the stationary one-shell matrix

ABK26 Lemma 3.19 on the shell-sum carrier for the block `(-1, 0]`, and the
energy of its canonical corrector from (J4). This gives the normalization
in AZ, Lemma 6.2.
-/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Corrector Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal Topology Matrix.Norms.Elementwise RealInnerProductSpace

namespace AnomalousScaling.Fresh

variable {d : ℕ} [NeZero d]

theorem volumeAverage_oneShellMatrix_energy_eq (l : ℤ)
    (j : ShellField d) (ξ : Vec d)
    (w : H10Function (openCubeSet (originCube d l)))
    (hw : IsZeroTraceDirichletRhsWeakSolution (fun _ ↦ 1) (openCubeSet (originCube d l)) w
      (fun x ↦ -matVecMul (j x) ξ)) :
    volumeAverage (cube (0 : Vec d) l) (fun x ↦
        vecNormSq (matVecMul (oneShellMatrix (cube_isDomain (0 : Vec d) l) j x) ξ)) =
      Homogenization.cubeAverage (originCube d l)
        (fun x ↦ vecDot (w.toH1Function.grad x) (w.toH1Function.grad x)) := by
  let Q := originCube d l
  let U := cube (0 : Vec d) l
  have hEq : U = openCubeSet Q := AnomalousScaling.cube_zero_eq l
  have hUc : IsOpenBoundedConvexDomain U := hEq ▸ isOpenBoundedConvexDomain_openCubeSet Q
  obtain ⟨u, hu, hg⟩ := exists_oneShell_h10_weak (cube_isDomain (0 : Vec d) l) hUc j ξ
  have h (V : Set (Vec d)) (hV : V = openCubeSet Q)
      (v : H10Function V)
      (hv : IsZeroTraceDirichletRhsWeakSolution (fun _ ↦ 1) V v
        (fun x ↦ -matVecMul (j x) ξ)) :
      (fun x ↦ v.toH1Function.grad x) =ᵐ[volume.restrict V] w.toH1Function.grad := by
    subst V
    have he := gradToVectorL2_eq_of_isZeroTraceDirichletRhsWeakSolution_openCubeSet Q hv hw
    have h₁ := v.toH1Function.coeFn_gradToVectorL2
    rw [he] at h₁
    exact h₁.symm.trans w.toH1Function.coeFn_gradToVectorL2
  have hg' := hg.trans (h U hEq u hu)
  rw [cubeAverage_eq_inv_cubeVolume_mul_setIntegral_openCubeSet]
  have hvol : (volume U).toReal = cubeVolume Q := by rw [hEq, volume_openCubeSet_toReal]
  unfold volumeAverage
  rw [← hvol]
  apply congrArg ((volume U).toReal⁻¹ * ·)
  have hμ : volume.restrict U = volume.restrict (openCubeSet Q) := congrArg volume.restrict hEq
  rw [← hμ]
  exact integral_congr_ae (hg'.mono fun _ hx ↦ congrArg vecNormSq hx)

theorem measurable_cubeAverage_path_dirichletEnergy (Q : TriadicCube d) (ξ : Vec d)
    (w : C(Vec d, Mat d) → H10Function (openCubeSet Q))
    (hw : ∀ f, IsZeroTraceDirichletRhsWeakSolution (fun _ ↦ 1) (openCubeSet Q) (w f)
      (fun x ↦ matVecMul (f x) ξ)) :
    Measurable fun f ↦ Homogenization.cubeAverage Q
      (fun x ↦ vecDot ((w f).toH1Function.grad x) ((w f).toH1Function.grad x)) := by
  have hG : Measurable (fun f ↦ (w f).toH1Function.gradToHilbertVectorL2) := by
    have he (f : C(Vec d, Mat d)) := gradToHilbertVectorL2_eq_dirichletGradientOfForcingClass
      (memVectorL2_openCubeSet_of_continuous Q (continuous_matVecMul_right f ξ))
      (hasPotentialZeroTraceClosureRealization_openCubeSet Q) (nonempty_openCubeSet Q)
      (isEllipticFieldOn_const_one_openCubeSet Q) (hw f)
    simp_rw [he]
    exact (continuous_dirichletGradientOfForcingClass _ _ _).measurable.comp
      (continuous_contMatrixFieldL2 Q ξ).measurable
  have h (f : C(Vec d, Mat d)) :
      Homogenization.cubeAverage Q (fun x ↦ vecDot ((w f).toH1Function.grad x) ((w f).toH1Function.grad x)) =
        (cubeVolume Q)⁻¹ * ‖(w f).toH1Function.gradToHilbertVectorL2‖ ^ 2 := by
    rw [cubeAverage_eq_inv_cubeVolume_mul_setIntegral_openCubeSet,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine congrArg ((cubeVolume Q)⁻¹ * ·) (integral_congr_ae ?_)
    filter_upwards [(w f).toH1Function.coeFn_gradToHilbertVectorL2] with x hx
    rw [hx, HilbertVec.inner_def]
    rfl
  simp_rw [h]
  exact (hG.norm.pow_const 2).const_mul _

omit [NeZero d] in
theorem toVec_realize_valuePathForcing (ξ : Vec d) (f : C(Vec d, Mat d)) (x : Vec d) :
    (realize (valuePathForcing ξ) f x).toVec = matVecMul (f x) ξ := by
  change (HilbertVec.ofVec (matVecMul (((x +ᵥ f) : C(Vec d, Mat d)) 0) ξ)).toVec = _
  rw [HilbertVec.toVec_ofVec, ShellField.vadd_apply, zero_add]

/-- ABK26 Lemma 3.19 and (J4), for the unit coordinate column of shell zero. -/
theorem tendsto_integral_volumeAverage_oneShellMatrix_column_sq (M : ABKModel d)
    (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (b : Fin d) :
    Filter.Tendsto (fun n : ℕ ↦ ∫ ω : ℤ → ShellField d,
      volumeAverage (cube (0 : Vec d) (n : ℤ)) (fun x ↦
        ∑ i, oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) x i b ^ 2)
      ∂M.P.toMeasure) Filter.atTop (𝓝 (cstar * Real.log 3)) := by
  classical
  let ξ : Vec d := Pi.single b 1
  let Q (n : ℕ) := originCube d (n : ℤ)
  have hξ : vecNorm ξ = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1
    rw [vecNorm_sq_eq_vecNormSq]
    simp [ξ, vecNormSq, vecDot, Pi.single_apply]
  let F (f : C(Vec d, Mat d)) (x : Vec d) := (realize (valuePathForcing ξ) f x).toVec
  have hF (f : C(Vec d, Mat d)) : Continuous (F f) := continuous_toVec_realize_valuePathForcing ξ f
  choose D hD using fun (n : ℕ) f ↦
    exists_isZeroTraceDirichletRhsWeakSolution_openCubeSet_of_continuous (Q n) (hF f).neg
  choose N hN using fun (n : ℕ) f ↦
    exists_isMeanZeroNeumannRhsWeakSolution_openCubeSet_of_continuous (Q n) (hF f).neg
  let G (n : ℕ) (f : C(Vec d, Mat d)) :=
    Homogenization.cubeAverage (Q n) (fun x ↦ vecDot ((D n f).toH1Function.grad x) ((D n f).toH1Function.grad x))
  have hlimit := (tendsto_integral_cubeAverage_dirichlet_neumann_shellSum
    M ξ (-1) 0 (Dfam := fun n f ↦ (D n f).toH1Function.grad)
    (Nfam := fun n f ↦ (N n f).toH1Function.grad)
    (fun n ↦ .of_forall fun f ↦ (D n f).isPotentialZeroTraceOn)
    (fun n ↦ .of_forall fun f ↦ isSolenoidalOn_grad_add_of_isZeroTraceDirichletRhsWeakSolution_one
      (memVectorL2_openCubeSet_of_continuous (Q n) (hF f)) (hD n f))
    (fun n ↦ .of_forall fun f ↦ (N n f).toH1Function.isPotentialOn)
    (fun n ↦ .of_forall fun f ↦ isSolenoidalZeroNormalTraceOn_grad_add_of_isMeanZeroNeumannRhsWeakSolution_one
      (memVectorL2_openCubeSet_of_continuous (Q n) (hF f)) (hN n f))).1
  have hIoc : Finset.Ioc (-1 : ℤ) 0 = {0} := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  rw [integral_normSq_shellSumCorrectorRepr_eq_display M hξ, hIoc, hM.1, hM.2.1,
    Finset.sum_singleton, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] at hlimit
  refine hlimit.congr fun n ↦ ?_
  have hG : Measurable (G n) := by
    refine measurable_cubeAverage_path_dirichletEnergy (Q n) (-ξ) (D n) fun f ↦ ?_
    have he : (fun x ↦ matVecMul (f x) (-ξ)) = fun x ↦ -F f x := by
      funext x
      rw [show F f x = _ from toVec_realize_valuePathForcing ξ f x]
      exact Matrix.mulVec_neg _ _
    rw [he]
    exact hD n f
  change (∫ f, G n f ∂(shellSumValuePathLaw M.P (-1) 0).toMeasure) = _
  rw [shellSumValuePathLaw_toMeasure,
    integral_map (measurable_shellSumValuePath (-1) 0).aemeasurable hG.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change G n (shellSumValuePath (-1) 0 ω) = _
  rw [show shellSumValuePath (-1) 0 ω = ShellField.valuePath (ω 0) from shellSumValuePath_pred_self 0 ω]
  have hw : IsZeroTraceDirichletRhsWeakSolution (fun _ ↦ 1) (openCubeSet (Q n))
      (D n (ShellField.valuePath (ω 0))) (fun x ↦ -matVecMul (ω 0 x) ξ) := by
    have he : (fun x ↦ -matVecMul (ω 0 x) ξ) = fun x ↦ -F (ShellField.valuePath (ω 0)) x := by
      funext x
      rw [show F (ShellField.valuePath (ω 0)) x = _ from toVec_realize_valuePathForcing ξ _ x]
      rfl
    rw [he]
    exact hD n _
  refine (volumeAverage_oneShellMatrix_energy_eq (n : ℤ) (ω 0) ξ _ hw).symm.trans ?_
  congr 1
  funext x
  let A := oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) x
  change vecNormSq (A.mulVec (Pi.single b 1)) = ∑ i, A i b ^ 2
  rw [Matrix.mulVec_single_one]
  simp only [vecNormSq, vecDot, pow_two, Matrix.col_apply]

end AnomalousScaling.Fresh
