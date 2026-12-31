module

public import AnomalousScaling.TwoLevel.Defs.Solutions
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.TwoLevel.Defs.Skew
import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# The equations of `u` and `w` on subdomains of the child

AZ `sections/12-local-stability.tex:10-12`: `-∇·a_L∇w = ∇·g` and `-∇·a_L∇u = ∇·g` in `W`, with
`g = f_{m,L} (u - (u)_W)`, in the form used on the cubes `81Q` of the Whitney family: on every
bounded convex domain `V ⊆ W`, for `H¹(V)` representatives of `u` and `w`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.TwoLevel

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- A test function of `V ⊆ D`, extended by zero, in the pairings over `D`. -/
theorem pairings_extend_test [NeZero d] {V D : Set (Vec d)} (hV : IsOpen V) (hD : IsOpen D)
    (hVD : V ⊆ D) (v : H10Function V) :
    ∃ T : ZeroTraceSobolev D,
      (∀ P : Vec d → Vec d,
        ∫ x in D, vecDot (P x) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x) =
          ∫ x in V, vecDot (P x) (v.toH1Function.grad x)) ∧
      ∀ f : Vec d → ℝ,
        ∫ x in D, f x * ZeroTraceSobolev.toL2 T x = ∫ x in V, f x * v.toH1Function.toFun x := by
  set v' : H10Function D := v.extendByZeroToOpenSuperset hV.measurableSet hD hVD with hv'
  set T : ZeroTraceSobolev D := ZeroTraceSobolev.ofH10Function v' with hT
  have hgrad : (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) : Vec d → Vec d)
      =ᵐ[volume.restrict D] v'.toH1Function.grad := by
    filter_upwards [v'.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T)] with x h1 h2
    rw [h2, hT, ZeroTraceSobolev.gradient_ofH10Function, h1]
    rfl
  have hval : (ZeroTraceSobolev.toL2 T : Vec d → ℝ) =ᵐ[volume.restrict D]
      v'.toH1Function.toFun := by
    rw [hT, ZeroTraceSobolev.toL2_ofH10Function]
    exact v'.toH1Function.coeFn_toScalarL2
  have hres : ∀ F G : Vec d → ℝ, (∀ x ∉ V, F x = 0) → (∀ x ∈ V, F x = G x) →
      ∫ x in D, F x = ∫ x in V, G x := fun F G h0 h1 ↦
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hVD
      fun x hx ↦ h0 x hx.2).trans (setIntegral_congr_fun hV.measurableSet h1)
  refine ⟨T, fun P ↦ ?_, fun f ↦ ?_⟩
  · refine (integral_congr_ae (g := fun x ↦ vecDot (P x) (v'.toH1Function.grad x))
      (hgrad.mono fun x hx ↦ by simp only [hx])).trans (hres _ _ (fun x hx ↦ ?_) fun x hx ↦ ?_)
    · have h : v'.toH1Function.grad x = 0 := Set.indicator_of_notMem hx _
      simp [h, vecDot]
    · have h : v'.toH1Function.grad x = v.toH1Function.grad x := Set.indicator_of_mem hx _
      rw [h]
  · refine (integral_congr_ae (g := fun x ↦ f x * v'.toH1Function.toFun x)
      (hval.mono fun x hx ↦ by simp only [hx])).trans (hres _ _ (fun x hx ↦ ?_) fun x hx ↦ ?_)
    · have h : v'.toH1Function.toFun x = 0 := Set.indicator_of_notMem hx _
      rw [h, mul_zero]
    · have h : v'.toH1Function.toFun x = v.toH1Function.toFun x := Set.indicator_of_mem hx _
      rw [h]

/-- The restriction to `V` of a function of `H¹₀(D)`, as an `H¹(V)` function. -/
theorem pairings_exists_h1_restrict [NeZero d] {V D : Set (Vec d)}
    (hD : IsOpenBoundedConvexDomain D) (hV : IsOpen V) (hVD : V ⊆ D) (s : ZeroTraceSobolev D) :
    ∃ F : H1Function V,
      F.toFun =ᵐ[volume.restrict V] ZeroTraceSobolev.toL2 s ∧
      F.grad =ᵐ[volume.restrict V] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient s) := by
  obtain ⟨S, hS1, hS2⟩ := ZeroTraceSobolev.exists_h10Function hD s
  refine ⟨S.toH1Function.restrict hV hVD, ?_, ?_⟩
  · refine ae_restrict_of_ae_restrict_of_subset hVD ?_
    exact hS1 ▸ S.toH1Function.coeFn_toScalarL2.symm
  · refine ae_restrict_of_ae_restrict_of_subset hVD ?_
    filter_upwards [S.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient s)] with x h1 h2
    change S.toH1Function.grad x = _
    rw [h2, ← hS2, h1]
    rfl

/-- The `H¹(V)` representative of `F(D, ξ, 0; a)` on `V ⊆ D`, and its equation in `V`. -/
private theorem pairings_exists_solution_rep [NeZero d] {V D : Set (Vec d)}
    (hD : IsOpenBoundedConvexDomain D) (hDd : IsOpen D ∧ Bornology.IsBounded D ∧ D.Nonempty)
    (hV : IsOpenBoundedConvexDomain V) (hVD : V ⊆ D) (a : CoeffField d)
    (ha : IsUniformlyElliptic D a) (ξ : Vec d) :
    ∃ F : H1Function V,
      F.toFun =ᵐ[volume.restrict V] solutionFun D hDd a ha ξ 0 ∧
      F.grad =ᵐ[volume.restrict V] solutionGrad D hDd a ha ξ 0 ∧
      ∀ v : H10Function V,
        ∫ x in V, vecDot (matVecMul (a x) (F.grad x)) (v.toH1Function.grad x) = 0 := by
  obtain ⟨S, hS1, hS2⟩ := pairings_exists_h1_restrict hD hV.isOpen hVD
    (solutionZeroTrace D hDd a ha ξ 0)
  have hlin : ContDiff ℝ 1 fun x : Vec d ↦ vecDot ξ x := by
    unfold vecDot
    fun_prop
  set A : H1Function V := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hV hlin with hA
  have hAfun : ∀ x, A.toFun x = vecDot ξ x := fun x ↦ rfl
  have hAgrad : ∀ x, A.grad x = ξ := fun x ↦ by
    funext k
    change fderiv ℝ (fun x : Vec d ↦ vecDot ξ x) x (basisVec k) = ξ k
    have h : (fun x : Vec d ↦ vecDot ξ x) =
        ⇑(∑ j, ξ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) := by
      funext y
      simp [vecDot]
    rw [h, ContinuousLinearMap.fderiv]
    simp [basisVec, Pi.single_apply]
  have hgrad : (A + S).grad =ᵐ[volume.restrict V] solutionGrad D hDd a ha ξ 0 := by
    filter_upwards [hS2] with x hx
    rw [H1Function.add_grad]
    change A.grad x + S.grad x = _
    rw [hAgrad, hx]
    rfl
  refine ⟨A + S, ?_, hgrad, fun v ↦ ?_⟩
  · filter_upwards [hS1] with x hx
    rw [H1Function.add_toFun]
    change A.toFun x + S.toFun x = _
    rw [hAfun, hx]
    rfl
  · obtain ⟨T, hT, -⟩ := pairings_extend_test hV.isOpen hD.isOpen hVD v
    have heq : ∫ x in D, vecDot (matVecMul (a x) (solutionGrad D hDd a ha ξ 0 x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x) = 0 := by
      refine ((eq_solution_iff D hDd a ha ξ 0 _).1 rfl T).trans (neg_eq_zero.2
        (integral_eq_zero_of_ae ?_))
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict D)] with x hx
      rw [hx]
      simp [vecDot]
    rw [hT] at heq
    refine (integral_congr_ae ?_).trans heq
    filter_upwards [hgrad] with x hx
    rw [hx]

/-- **The equations of `u` and `w`** (`12:10-12`) on a bounded convex domain `V ⊆ W`:
`-∇·a_L∇u = ∇·g` and `-∇·a_L∇w = ∇·g` in `V`. -/
theorem pairings_exists_two_level_rep [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (h₂ : cube (latticePt n i.1.1) L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m)
    (ω : ℤ → ShellField d) (ξ : Vec d) {V : Set (Vec d)} (hV : IsOpenBoundedConvexDomain V)
    (hVW : V ⊆ cube (latticePt n i.1.1) L) :
    ∃ Fu Fw : H1Function V,
      Fu.toFun =ᵐ[volume.restrict V] twoU M n m ω ξ ∧
      Fw.toFun =ᵐ[volume.restrict V] twoW M hs i ω ξ ∧
      Fu.grad =ᵐ[volume.restrict V]
        solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0 ∧
      Fw.grad =ᵐ[volume.restrict V] (fun x ↦
        solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
            (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0 x -
          solutionGrad (cube (latticePt n i.1.1) L) (cube_isDomain _ L) (coeffField M.nu L ω)
            (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
            (matVecMul (1 + blockFresh M hs i ω) ξ) 0 x) ∧
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) V Fu (twoG M n L m i.1.1 ω ξ) ∧
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) V Fw (twoG M n L m i.1.1 ω ξ) := by
  obtain ⟨Fu, hu1, hu2, hu3⟩ := pairings_exists_solution_rep
    (isOpenBoundedConvexDomain_cube _ m) (cube_isDomain (latticePt n (0 : Fin d → ℤ)) m) hV
    (hVW.trans h₂) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ
  obtain ⟨Fv, hv1, hv2, hv3⟩ := pairings_exists_solution_rep
    (isOpenBoundedConvexDomain_cube _ L) (cube_isDomain (latticePt n i.1.1) L) hV
    hVW (coeffField M.nu L ω)
    (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
    (matVecMul (1 + blockFresh M hs i ω) ξ)
  have hVb : Bornology.IsBounded V :=
    (cube_isDomain (latticePt n i.1.1) L).2.1.subset hVW
  have haV := coeffField_isUniformlyElliptic M.nu_pos L ω hVb
  have hg : ∀ F : H1Function V, MemLp F.grad 2 (volume.restrict V) := fun F ↦
    F.grad_memVectorL2
  have hu : IsDivFormWeakSolutionOn (coeffField M.nu L ω) V Fu
      (twoG M n L m i.1.1 ω ξ) := by
    intro φ
    set K : Vec d → Mat d := shellBand ω L m with hK
    have hsplit : ∀ x, coeffField M.nu m ω x = coeffField M.nu L ω x + K x := fun x ↦
      coeffField_eq_add_shellBand M.nu ω L m x
    have hI1 : Integrable (fun x ↦ vecDot (matVecMul (coeffField M.nu L ω x) (Fu.grad x))
        (φ.toH1Function.grad x)) (volume.restrict V) :=
      integrable_vecDot_matVecMul haV.1 (hg Fu) (hg _)
    have hKm := memLp_shellBand_mulVec ω L m hVb hV.isOpen.measurableSet (hg Fu)
    have hI2 : Integrable (fun x ↦ vecDot (matVecMul (K x) (Fu.grad x))
        (φ.toH1Function.grad x)) (volume.restrict V) :=
      integrable_finsetSum _ fun k _ ↦
        (memLp_pi_iff.1 hKm k).integrable_mul (memLp_pi_iff.1 (hg _) k)
    have hsum : (∫ x in V, vecDot (matVecMul (coeffField M.nu L ω x) (Fu.grad x))
          (φ.toH1Function.grad x)) +
        ∫ x in V, vecDot (matVecMul (K x) (Fu.grad x)) (φ.toH1Function.grad x) = 0 := by
      rw [← integral_add hI1 hI2, ← hu3 φ]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [hsplit, vecDot, matVecMul, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    have hskew := two_skew hV (K := K) (contDiff_shellBand ω L m)
      (matTranspose_shellBand ω L m) Fu
      (volumeAverage (cube (latticePt n i.1.1) L) (twoU M n m ω ξ)) φ
    have hrhs : ∫ x in V, (Fu x - volumeAverage (cube (latticePt n i.1.1) L)
          (twoU M n m ω ξ)) * vecDot (DivergenceFormProcess.Decay.skewFieldDiv K x)
          (φ.toH1Function.grad x) =
        ∫ x in V, vecDot (twoG M n L m i.1.1 ω ξ x) (φ.toH1Function.grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [hu1] with x hx
      have hx' : Fu x = twoU M n m ω ξ x := hx
      rw [hx']
      simp only [twoG, bandForcing, ← hK, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_assoc]
    rw [← hrhs, ← hskew]
    exact eq_neg_of_add_eq_zero_left hsum
  refine ⟨Fu, Fu - Fv, hu1, ?_, hu2, ?_, hu, fun φ ↦ ?_⟩
  · filter_upwards [hu1, hv1] with x hx hx'
    rw [H1Function.sub_toFun]
    change Fu.toFun x - Fv.toFun x = _
    rw [hx, hx']
    rfl
  · filter_upwards [hu2, hv2] with x hx hx'
    rw [H1Function.sub_grad]
    change Fu.grad x - Fv.grad x = _
    rw [hx, hx']
  · have hI : ∀ F : H1Function V, Integrable (fun x ↦
        vecDot (matVecMul (coeffField M.nu L ω x) (F.grad x)) (φ.toH1Function.grad x))
        (volume.restrict V) := fun F ↦ integrable_vecDot_matVecMul haV.1 (hg F) (hg _)
    rw [← hu φ, ← sub_zero (∫ x in V, vecDot (matVecMul (coeffField M.nu L ω x) (Fu.grad x))
      (φ.toH1Function.grad x)), ← hv3 φ, ← integral_sub (hI Fu) (hI Fv)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [H1Function.sub_grad, vecDot, matVecMul, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib, sub_mul]

end AnomalousScaling.LocalStability
