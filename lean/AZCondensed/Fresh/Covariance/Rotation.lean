module

public import AZCondensed.Frozen.Defs.conjShell
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import AZCondensed.Model.Measurability.Rotation

/-! # Orthogonal transport in the stationary shell equation -/

public section

open MeasureTheory Homogenization Matrix
open Algsuperdiff.Frozen.Assumptions

namespace AZCondensed.Fresh.Covariance

variable {d : ℕ}

private theorem euclideanGradient_comp_mulVec (R : Mat d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Vec d) :
    euclideanGradient (fun y ↦ φ (matVecMul R y)) x =
      matVecMul Rᵀ (euclideanGradient φ (matVecMul R x)) := by
  let L : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin R).toContinuousLinearMap
  have hd : HasFDerivAt (fun y ↦ φ (matVecMul R y))
      ((fderiv ℝ φ (matVecMul R x)).comp L) x :=
    ((hφ.differentiable (by simp)) (matVecMul R x)).hasFDerivAt.comp x L.hasFDerivAt
  ext i
  have hL : L (basisVec i) = ∑ j : Fin d, R j i • basisVec j := by
    funext j
    change (R *ᵥ Pi.single i 1) j = _
    simp [Finset.sum_apply, Pi.smul_apply, basisVec_apply]
  change fderiv ℝ (fun y ↦ φ (matVecMul R y)) x (basisVec i) =
    ∑ j, R j i * fderiv ℝ φ (matVecMul R x) (basisVec j)
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, hL, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Rotating a field of zero weak divergence preserves its zero divergence. -/
theorem integral_gradient_dot_rotate_eq_zero {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {G : Vec d → Vec d}
    (hG : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, vecDot (euclideanGradient φ x) (G x)) = 0)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, vecDot (euclideanGradient φ x) (matVecMul Rᵀ (G (matVecMul R x)))) = 0 := by
  have hL (x : Vec d) : matVecMul Rᵀ (matVecMul R x) = x := by
    change Rᵀ *ᵥ (R *ᵥ x) = x
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).1 hR, one_mulVec]
  have hM (x : Vec d) : matVecMul R (matVecMul Rᵀ x) = x := by
    change R *ᵥ (Rᵀ *ᵥ x) = x
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).1 hR, one_mulVec]
  let T (A : Mat d) : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin A).toContinuousLinearMap
  let ψ := fun y ↦ φ (matVecMul Rᵀ y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (T Rᵀ).contDiff
  let e : Vec d ≃ₜ Vec d :=
    ⟨⟨matVecMul Rᵀ, matVecMul R, hM, hL⟩, (T Rᵀ).continuous, (T R).continuous⟩
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph e
  have hp := Model.setIntegral_comp_rotation hR (U := Set.univ) (V := Set.univ) (by simp)
    (fun y ↦ vecDot (euclideanGradient ψ y) (G y))
  simp only [Measure.restrict_univ] at hp
  rw [← hG ψ hψ hψc, ← hp]
  apply integral_congr_ae
  filter_upwards with x
  have he : euclideanGradient ψ (matVecMul R x) = matVecMul R (euclideanGradient φ x) := by
    dsimp only [ψ]
    rw [euclideanGradient_comp_mulVec _ hφ, hL, transpose_transpose]
  rw [he, ← Model.rotation_vecDot hR, hM]

/-- Shell conjugation intertwines translations in the rotated coordinates. -/
theorem conjShell_translate (R : Mat d) (x : Vec d) (j : ShellField d) :
    conjShell R (ShellField.translate (matVecMul R x) j) =
      ShellField.translate x (conjShell R j) := by
  apply ShellField.ext
  intro y
  change Rᵀ * j (matVecMul R y + matVecMul R x) * R =
    Rᵀ * j (matVecMul R (y + x)) * R
  rw [show matVecMul R (y + x) = matVecMul R y + matVecMul R x from mulVec_add _ _ _]

end AZCondensed.Fresh.Covariance
