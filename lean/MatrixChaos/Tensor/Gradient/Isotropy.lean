module

public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
import MatrixChaos.Tensor.Gradient.Difference
import MatrixChaos.Tensor.Class.Classification
import MatrixChaos.Tensor.Algebra.Contract
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Function.L2Space

/-! Rotating an isotropic field conjugates its Jacobian at the origin. For a divergence-free
stationary Gaussian field, the conjugation-invariant covariance has equal isotropic parameters. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Tensor

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

private theorem jacobian_rotate_zero
    {f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hf : DifferentiableAt ℝ f 0)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    DifferentiableAt ℝ (fun x => R *ᵥ f (Matrix.toEuclideanLin Rᵀ x)) 0 ∧
    jacobian (fun x => R *ᵥ f (Matrix.toEuclideanLin Rᵀ x)) 0 = R * jacobian f 0 * Rᵀ := by
  let A := (Matrix.toEuclideanLin Rᵀ).toContinuousLinearMap
  let B := R.toLin'.toContinuousLinearMap
  let F := fderiv ℝ f 0
  have h := B.hasFDerivAt.comp 0
    ((show HasFDerivAt f F (A 0) by rw [map_zero]; exact hf.hasFDerivAt).comp 0 A.hasFDerivAt)
  have he (g : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :
      jacobian g 0 =
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (Pi.basisFun ℝ (Fin d))
          (fderiv ℝ g 0).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  change HasFDerivAt (fun x => R *ᵥ f (Matrix.toEuclideanLin Rᵀ x))
    (B.comp (F.comp A)) 0 at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [he, he, h.fderiv]
  change LinearMap.toMatrix _ _
      (R.toLin'.comp ((fderiv ℝ f 0).toLinearMap.comp (Matrix.toEuclideanLin Rᵀ))) = _
  rw [LinearMap.toMatrix_comp _ (Pi.basisFun ℝ (Fin d)),
    LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    ← Matrix.toLin_eq_toLin', Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin, Matrix.mul_assoc]

private theorem jacobian_zero_conj_invariant (hiso : IsIsotropicField P ψ)
    (hψ : ∀ ω, DifferentiableAt ℝ (ψ ω) 0) (R : Matrix (Fin d) (Fin d) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    covTensor P (fun ω => R * jacobian (ψ ω) 0 * Rᵀ) =
      covTensor P (fun ω => jacobian (ψ ω) 0) := by
  have h := identDistrib_jacobian_zero (hiso R hR)
    (fun ω => (jacobian_rotate_zero (hψ ω) R).1) hψ
  simp only [fun ω => (jacobian_rotate_zero (hψ ω) R).2] at h
  ext i j k l
  exact (h.comp (u := fun M => M i j * M k l) (by fun_prop)).integral_eq

/-- The covariance of the Jacobian at the origin has equal symmetric and skew parameters. -/
theorem jacobian_zero_hasCov_isoTensor (hd : 2 ≤ d)
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P) (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0)
    (hstat : IsStationaryField P ψ) (hiso : IsIsotropicField P ψ)
    (hψ : ∀ ω, DifferentiableAt ℝ (ψ ω) 0) (hdiv : ∀ ω, (jacobian (ψ ω) 0).trace = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ HasCov P (fun ω => jacobian (ψ ω) 0) (isoTensor d s s) := by
  let G (ω : Ω) := jacobian (ψ ω) 0
  have hG := (jacobian_zero_gaussian_centered hgauss hcent hψ).2
  obtain ⟨s, o, hs, _, hT⟩ := covTensor_exists_isoTensor hd hG
    (Filter.Eventually.of_forall hdiv) (jacobian_zero_conj_invariant hiso hψ)
  let a : Fin d := ⟨0, by omega⟩
  have hsq := matrixIntegral_jacobian_zero_mul_self hgauss hcent hstat hψ hdiv
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M a a) hsq
  change (∫ ω, ∑ j : Fin d, G ω a j * G ω j a ∂P) = 0 at h
  rw [integral_finsetSum (f := fun j ω => G ω a j * G ω j a) Finset.univ
    (fun j _ => (hG a j).1.integrable_mul (hG j a).1)] at h
  change (∑ j, covTensor P G a j j a) = 0 at h
  rw [hT, sum_isoTensor_ijjl hd, ite_eq_left rfl, mul_one, tensorH] at h
  have hso := sub_eq_zero.mp h
  exact ⟨s, hs, hG, hso ▸ hT⟩

end MatrixChaos.Tensor
