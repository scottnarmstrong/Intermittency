module

public import SpontaneousStochasticity.Frozen.Defs.CurrentWithDivergence
public import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Homogenization.Book.Ch02.DoubledResponse
import SpontaneousStochasticity.Cellpair.ViscousDensity
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Homogenization.CoarseGraining.ThetaEllipticity

/-! # The flux and doubled energy of a unit-discount Dirichlet solution -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Cellpair Homogenization Homogenization.Book.Ch02 MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal RealInnerProductSpace

/-- The current of a unit-discount Dirichlet weak solution is square
integrable and its negative divergence is the load minus the solution. -/
theorem exists_oplimit_viscous_current {d : ℕ} {Q : Opens (Vec d)}
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    {a : CoeffField d} {nu upper : ℝ} (ha : IsEllipticFieldOn nu upper Q a)
    (u : H10Function (Q : Set (Vec d))) (f : ScalarL2 (Q : Set (Vec d)))
    (hw : DivergenceFormProcess.Form.IsScalarForcedWeakSolution a Q
      (fun x => f x - u.toH1Function.toFun x) u.toH1Function) :
    ∃ J : CurrentWithDivergence Q,
      (∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), ∀ i : Fin d,
        J.1.1 x i = matVecMul (a x) (u.toH1Function.grad x) i) ∧
      J.1.2 = f - u.toH1Function.toScalarL2 := by
  let F (x : Vec d) := matVecMul (a x) (u.toH1Function.grad x)
  have hF : MemVectorL2 (Q : Set (Vec d)) F :=
    memVectorL2_matVecMul_of_isEllipticFieldOn ha u.toH1Function.grad_memVectorL2
  let J := toHilbertVectorL2OfVecField hF
  let G := f - u.toH1Function.toScalarL2
  have hJ : ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), ∀ i : Fin d, J x i = F x i := by
    filter_upwards [coeFn_toHilbertVectorL2OfVecField hF] with x hx i
    exact congrArg (fun y : HilbertVec d => y i) hx
  have hG : ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), G x = f x - u.toH1Function.toFun x := by
    filter_upwards [Lp.coeFn_sub f u.toH1Function.toScalarL2,
      u.toH1Function.coeFn_toScalarL2] with x hx hu
    exact hx.trans (congrArg (fun y => f x - y) hu)
  refine ⟨⟨⟨J, G⟩, ?_⟩, hJ, rfl⟩
  intro φ
  let : IsFiniteMeasure (volume.restrict (Q : Set (Vec d))) := hQ.isFiniteMeasure_restrict_volume
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (⇑φ) := φ.contDiff
  have hb := killed_flux_weak_test_smooth Q.isOpen hw.2 hφ
    (memH10_of_contDiff Q.isOpen hφ φ.hasCompactSupport φ.tsupport_subset)
  refine (integral_congr_ae ?_).trans (hb.trans (integral_congr_ae ?_))
  · filter_upwards [hJ] with x hx
    exact Finset.sum_congr rfl fun i _ => congrArg (· * fderiv ℝ (⇑φ) x (basisVec i)) (hx i)
  · filter_upwards [hG] with x hx
    exact congrArg (· * φ x) hx.symm

/-- The unhalved doubled energy of the constitutive current equals twice
the viscous gradient energy. -/
theorem oplimit_viscous_current_energy {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (nu : {r : ℝ // 0 < r}) (reverse : Bool)
    (u : H1Function (openCubeSet Q))
    (J : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
    (hJ : ∀ᵐ x ∂volume.restrict (openCubeSet Q), ∀ i : Fin d,
      J.1.1 x i = matVecMul ((anchoredCellCoeff hg j (cubeDomain Q) nu reverse).toCoeffField x)
        (u.grad x) i) :
    let Z : DoubledField d := ⟨u.grad, fun x i => J.1.1 x i⟩
    (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
      (anchoredCellCoeff hg j (cubeDomain Q) nu reverse) Z Z x) =
        2 * nu.1 * ‖u.gradToHilbertVectorL2‖ ^ 2 := by
  intro Z
  let k (x : Vec d) := if reverse then -anchoredStream hg j x else anchoredStream hg j x
  have hk (x : Vec d) : matTranspose (k x) = -k x := by
    have hs := killed_anchoredStream_skew hg j x
    cases reverse
    · exact hs
    · simp only [k, ite_true, matTranspose, Matrix.transpose_neg]
      exact congrArg Neg.neg hs
  rw [← real_inner_self_eq_norm_sq]
  change _ = 2 * nu.1 * inner ℝ (toHilbertVectorL2OfVecField u.grad_memVectorL2)
    (toHilbertVectorL2OfVecField u.grad_memVectorL2)
  rw [inner_toHilbertVectorL2OfVecField_eq_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hJ] with x hx
  have he : (fun i => J.1.1 x i) =
      matVecMul ((anchoredCellCoeff hg j (cubeDomain Q) nu reverse).toCoeffField x) (u.grad x) :=
    funext hx
  change blockVecDot (u.grad x, fun i => J.1.1 x i)
    (blockMatVecMul (blockMatrixOfCoeff ((anchoredCellCoeff hg j (cubeDomain Q) nu reverse).toCoeffField x))
      (u.grad x, fun i => J.1.1 x i)) = _
  rw [he, anchoredCellCoeff_apply, show (if reverse then -anchoredStream hg j x else
    anchoredStream hg j x) = k x from rfl, cellpair_viscous_quadratic nu.2 (hk x),
    add_matVecMul, matVecMul_smul_one, add_sub_cancel_right]
  change _ = 2 * nu.1 * vecNormSq (u.grad x)
  rw [vecNormSq_smul]
  field_simp [nu.2.ne']
  ring

end SpontaneousStochasticity.CurrentOperatorLimit
