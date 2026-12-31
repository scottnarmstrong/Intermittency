module

public import MatrixChaos.Composition.Driver.Euler
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # The transposed Jacobian of an Euler composition

The matrix of the Jacobian of `flowEuler V b π ω` at `x` is the ordered product, later steps on the
left, of `1 + b • D(ΔV)` at the intermediate positions (`fderiv_flowEuler`). Transposing, the
transposed Jacobian is the product of the transposed factors `1 + b • (D ΔV)ᵀ`, the earliest step on
the left (`sections/07-pf-composition.tex:3`).
-/

public section

open Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}

/-- The matrix of a continuous endomorphism of `ℝ^d` in the standard basis, as a monoid hom. -/
private noncomputable def lawJacMat :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →* Matrix (Fin d) (Fin d) ℝ where
  toFun L := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
  map_one' := by
    rw [ContinuousLinearMap.toLinearMap_one]
    exact LinearMap.toMatrix_one _
  map_mul' L M := by
    rw [ContinuousLinearMap.toLinearMap_mul]
    exact LinearMap.toMatrix_mul _ _ _

private theorem lawJacMat_fderiv (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    lawJacMat (fderiv ℝ f x) = jacobian (fun y => (f y : Fin d → ℝ)) x :=
  (jacobian_eq_toMatrix_fderiv f x).symm

private theorem lawJacMat_step (c : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    lawJacMat (1 + c • L) = 1 + c • lawJacMat L := by
  simp [lawJacMat]

/-- The transposed Jacobian of the Euler composition over `π` at `x`: the product, earliest step
first, of `1 + b • (D ΔV)ᵀ` at the positions `flowEuler V b (π.take (k + 1)) ω x`. -/
theorem jacobian_transpose_flowEuler (hV : ∀ u ω, Differentiable ℝ (V u ω)) (π : List ℝ≥0)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (jacobian (fun y => (flowEuler V b π ω y : Fin d → ℝ)) x)ᵀ =
      ((List.range (π.length - 1)).map fun k =>
        1 + b (π.getD k 0) (π.getD (k + 1) 0) •
          (jacobian (fun y => ((V (π.getD (k + 1) 0) ω y - V (π.getD k 0) ω y :
            EuclideanSpace ℝ (Fin d)) : Fin d → ℝ))
            (flowEuler V b (π.take (k + 1)) ω x))ᵀ).prod := by
  rw [← lawJacMat_fderiv, fderiv_flowEuler hV, map_list_prod, Matrix.transpose_list_prod,
    List.map_map, List.map_reverse, List.map_reverse, List.reverse_reverse, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_apply, lawJacMat_step, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, lawJacMat_fderiv]

end MatrixChaos
