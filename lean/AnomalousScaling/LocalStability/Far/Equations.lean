module

public import AnomalousScaling.LocalStability.Exact.Adjoint
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.TwoLevel.Defs.Skew
import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# Adjoint equations on the chain cubes

The centered coefficient has the same error after transposition, and the fresh drift
in the equation of the difference has the divergence form used at
AZ `sections/12-local-stability.tex:371,376`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open DivergenceFormProcess.Decay
open AnomalousScaling.TwoLevel

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem far_coarseJ_transpose (U : Set (Vec d)) (a : CoeffField d) (σ : ℝ) :
    coarseJ U (fun x ↦ matTranspose (a x)) σ = coarseJ U a σ := by
  have hh : adjointCoeffField (adjointCoeffField a) = a := by
    funext x
    exact Matrix.transpose_transpose (a x)
  change sSup (coarseJValueSet U (adjointCoeffField a) σ) = sSup (coarseJValueSet U a σ)
  congr 1
  unfold coarseJValueSet
  simp only [hh, max_comm]

/-- Transposition preserves the homogenization error of a uniformly elliptic field. -/
theorem far_homogErrorS_transpose [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {y : Vec d} {l : ℤ} {b : CoeffField d}
    (hb : IsUniformlyElliptic (rotCube R y l) b) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    homogErrorS s R y l (fun x ↦ matTranspose (b x)) σ = homogErrorS s R y l b σ := by
  have h := hasSum_homogErrorS_sq hR hb hs hσ
  have ht := hasSum_homogErrorS_sq hR (isUniformlyElliptic_matTranspose hb) hs hσ
  simp only [far_coarseJ_transpose] at ht
  exact (sq_eq_sq₀ (homogErrorS_nonneg hs ..) (homogErrorS_nonneg hs ..)).1 (ht.unique h)

/-- The equation of either adjoint restricted to a subdomain, with the readout flux
as its divergence forcing. -/
theorem loc_far_readout_eq [NeZero d] {V U : Set (Vec d)} (hV : IsOpen V)
    (hU : IsOpenBoundedConvexDomain U) (hVU : V ⊆ U) {z' : Vec d} {L' : ℤ}
    (b : CoeffField d) (ζ : Vec d) (φ : ZeroTraceSobolev U)
    (hφ : IsWeakSolution U b 0 (((memLp_readoutFlux z' L' ζ).restrict U).toLp _) φ)
    (v : H1Function V)
    (hv : v.grad =ᵐ[volume.restrict V] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)) :
    IsDivFormWeakSolutionOn b V v (readoutFlux z' L' ζ) := by
  intro t
  let G := fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x
  obtain ⟨T, ht, _⟩ := pairings_extend_test hV hU.isOpen hVU t
  let g := ((memLp_readoutFlux z' L' ζ).restrict U).toLp (readoutFlux z' L' ζ)
  have heq := hφ T
  have hg : (g : Vec d → Vec d) =ᵐ[volume.restrict U] readoutFlux z' L' ζ := MemLp.coeFn_toLp _
  have hflux : (∫ x in U, vecDot (g x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x)) =
      ∫ x in U, vecDot (readoutFlux z' L' ζ x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x) :=
    integral_congr_ae (hg.mono fun x hx ↦ congrArg
      (fun w ↦ vecDot w (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x)) hx)
  change (∫ x in U, vecDot (matVecMul (b x) (0 + G x))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x)) =
    -(∫ x in U, vecDot (g x) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x)) at heq
  simp only [zero_add] at heq
  rw [hflux, ht (fun x ↦ matVecMul (b x) (G x)), ht (readoutFlux z' L' ζ)] at heq
  exact (integral_congr_ae (hv.mono fun x hx ↦
    congrArg (fun w ↦ vecDot (matVecMul (b x) w) (t.grad x)) hx)).trans heq

/-- The weak equation of the adjoint difference on a subdomain of (W), with the fresh
forcing in divergence form. Subtracting any constant from the fine adjoint inside the forcing
preserves the equation. -/
theorem loc_far_difference_eq [NeZero d] {ν : ℝ} (hν : 0 < ν)
    {σ : ℤ → ℝ} {z z' x₀ : Vec d} {L' L m : ℤ}
    (hlo : ∃ c > 0, ∀ l, c ≤ σ l) (hhi : ∃ B, ∀ l ≤ L' + 1, σ l ≤ B)
    (hWU : cube z L ⊆ cube x₀ m) (ω : ℤ → ShellField d) (ζ : Vec d)
    (φ : ZeroTraceSobolev (cube z L)) (φp : ZeroTraceSobolev (cube x₀ m))
    (hφ : ∀ t : ZeroTraceSobolev (cube z L),
      ∫ x in cube z L, vecDot (matVecMul (matTranspose (patchCoeff ν σ (cube z' L') L' L ω x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in cube z L, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x)
    (hφp : ∀ t : ZeroTraceSobolev (cube x₀ m),
      ∫ x in cube x₀ m, vecDot (matVecMul
          (matTranspose (patchCoeffFine ν σ (cube z' L') L' L m ω x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in cube x₀ m, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x)
    {V : Set (Vec d)} (hV : IsOpenBoundedConvexDomain V) (hVW : V ⊆ cube z L)
    (u up : H1Function V)
    (hu : u.grad =ᵐ[volume.restrict V] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ))
    (hup : up.grad =ᵐ[volume.restrict V] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp))
    (c : ℝ) :
    IsDivFormWeakSolutionOn (fun x ↦ matTranspose (patchCoeff ν σ (cube z' L') L' L ω x))
      V (up - u) (fun x ↦ (c - up x) • bandForcing ω m L x) := by
  intro t
  let a := fun x ↦ matTranspose (patchCoeff ν σ (cube z' L') L' L ω x)
  let D := fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x -
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x
  let K := shellBand ω L m
  have hK : ∀ i j, ContDiff ℝ 2 fun x ↦ K x i j := contDiff_shellBand ω L m
  have hskew : ∀ x, matTranspose (K x) = -K x := matTranspose_shellBand ω L m
  obtain ⟨T, hgrad, hval⟩ := pairings_extend_test hV.isOpen
    (isOpenBoundedConvexDomain_cube z L).isOpen hVW t
  have heq := loc_exact_psi hν hlo hhi hWU ω ζ φ φp hφ hφp T
  have hleft := hgrad (fun x ↦ matVecMul (a x) (D x))
  have hright := hval (fun x ↦ -vecDot (bandForcing ω m L x)
    (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x))
  change (∫ x in cube z L, vecDot (matVecMul (a x) (D x))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x)) = _ at heq
  rw [hleft, hright] at heq
  refine (integral_congr_ae (g := fun x ↦ vecDot (matVecMul (a x) (D x))
    (t.toH1Function.grad x)) ?_).trans (heq.trans ?_)
  · filter_upwards [hu, hup] with x hx hx'
    rw [H1Function.sub_grad]
    change vecDot (matVecMul (a x) (up.grad x - u.grad x)) (t.grad x) = _
    rw [hx, hx']
  · let U := cube x₀ m
    have hU := isOpenBoundedConvexDomain_cube x₀ m
    have hVU := hVW.trans hWU
    obtain ⟨P, -, hP⟩ := ZeroTraceSobolev.exists_h10Function hU φp
    let T' : H10Function U := t.extendByZeroToOpenSuperset hV.isOpen.measurableSet hU.isOpen hVU
    have hPU : P.toH1Function.grad =ᵐ[volume.restrict U]
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) := by
      filter_upwards [P.toH1Function.coeFn_gradToHilbertVectorL2,
        coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)] with x hx hy
      rw [hy, ← hP, hx]
      rfl
    have hPV : P.toH1Function.grad =ᵐ[volume.restrict V] up.grad :=
      (show P.toH1Function.grad =ᵐ[volume.restrict V]
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) from
        ae_restrict_of_ae_restrict_of_subset hVU hPU).trans hup.symm
    have hh := integral_vecDot_matVecMul_grad_eq_neg hU.isOpen.measurableSet hU.isBoundedDomain
      (fun i j ↦ (hK i j).of_le one_le_two) hskew P T'
    have hres (f : Vec d → ℝ) (hf : ∀ x ∉ V, f x = 0) :
        (∫ x in U, f x) = ∫ x in V, f x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hVU fun x hx ↦ hf x hx.2
    rw [hres _ (fun x hx ↦ by
      have hz : T'.grad x = 0 := Set.indicator_of_notMem hx _
      simp [hz, vecDot]),
      hres _ (fun x hx ↦ by
        have hz : T'.toFun x = 0 := Set.indicator_of_notMem hx _
        rw [hz, zero_mul])] at hh
    have hrel₁ : ∫ x in V, vecDot (matVecMul (K x) (P.grad x)) (T'.grad x) =
        ∫ x in V, vecDot (matVecMul (K x) (up.grad x)) (t.grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [hPV, ae_restrict_mem hV.isOpen.measurableSet] with x hx hxV
      rw [hx, show T'.grad x = t.grad x from Set.indicator_of_mem hxV _]
    have hrel₂ : ∫ x in V, T'.toFun x * vecDot (skewFieldDiv K x) (P.grad x) =
        ∫ x in V, t.toFun x * vecDot (skewFieldDiv K x) (up.grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [hPV, ae_restrict_mem hV.isOpen.measurableSet] with x hx hxV
      rw [hx, show T'.toFun x = t.toFun x from Set.indicator_of_mem hxV _]
    rw [hrel₁, hrel₂] at hh
    have h₂ := two_skew hV hK hskew up c t
    have h₃ : (∫ x in V, -vecDot (bandForcing ω m L x)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x) * t.toH1Function.toFun x) =
        -∫ x in V, t.toH1Function.toFun x * vecDot (skewFieldDiv K x) (up.grad x) := by
      rw [← integral_neg]
      refine integral_congr_ae (hup.mono fun x hx ↦ ?_)
      change -vecDot (bandForcing ω m L x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x) * t.toFun x =
          -(t.toFun x * vecDot (skewFieldDiv K x) (up.grad x))
      rw [hx, neg_mul, mul_comm (t.toH1Function.toFun x)]
      rfl
    rw [h₃, ← hh, h₂]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
      ← Finset.sum_neg_distrib, ← neg_mul]
    rw [neg_sub]
    rfl

end AnomalousScaling.LocalStability
