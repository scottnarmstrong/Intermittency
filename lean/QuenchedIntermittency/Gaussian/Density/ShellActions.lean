module

public import QuenchedIntermittency.Gaussian.Support.SmoothWitness
public import QuenchedIntermittency.Gaussian.Density.Symbols
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Orthogonal actions on shell divergences

Column divergence intertwines the action of an orthogonal matrix on skew fields with
the corresponding vector-field action.
-/

public section

open Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Gaussian

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def densityMatrix (R : E ≃ₗᵢ[ℝ] E) : Mat d :=
  R.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

private theorem densityMatrix_orthogonal (R : E ≃ₗᵢ[ℝ] E) :
    densityMatrix R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  R.toMatrix_mem_unitaryGroup _ _

private theorem densityMatrix_mulVec (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    densityMatrix R *ᵥ densityCoordinates x = densityCoordinates (R x) := by
  exact R.toLinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis x

private theorem densityMatrix_transpose_mulVec (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    (densityMatrix R).transpose *ᵥ densityCoordinates x = densityCoordinates (R.symm x) := by
  nth_rw 1 [← R.apply_symm_apply x]
  rw [← densityMatrix_mulVec R (R.symm x), Matrix.mulVec_mulVec,
    ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (densityMatrix_orthogonal R)), Matrix.one_mulVec]

/-- Rotate a shell by the Euclidean isometry acting on its divergence. -/
noncomputable def densityRotateShell (R : E ≃ₗᵢ[ℝ] E) (f : ShellField d) : ShellField d :=
  conjShell (matTranspose (densityMatrix R)) f

/-- This rotation preserves shell-zero support for a rotation-invariant law. -/
theorem densityRotateShell_mem_support (M : ABKModel d) (hR : IsRotationInvariant M)
    (R : E ≃ₗᵢ[ℝ] E) {f : ShellField d}
    (hf : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support) :
    densityRotateShell R f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support :=
  shellZero_conj_mem_support M hR (densityMatrix_orthogonal R) hf

private theorem densityRotateShell_value (R : E ≃ₗᵢ[ℝ] E) (f : ShellField d) (x : E) :
    (densityRotateShell R f).val.1 (densityCoordinates x) =
      densityMatrix R * f.val.1 (densityCoordinates (R.symm x)) * (densityMatrix R).transpose := by
  have he := densityMatrix_transpose_mulVec R x
  change (densityMatrix R).transpose.transpose *
    f.val.1 ((densityMatrix R).transpose *ᵥ densityCoordinates x) *
      (densityMatrix R).transpose = _
  rw [he, Matrix.transpose_transpose]

/-- Rotating a smooth compactly supported shell preserves smoothness and compact support. -/
theorem densityRotateShell_smooth_compact (R : E ≃ₗᵢ[ℝ] E) (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1) :
    ContDiff ℝ (⊤ : ℕ∞) (densityRotateShell R f).val.1 ∧
      HasCompactSupport (densityRotateShell R f).val.1 := by
  let L : Vec d ≃L[ℝ] Vec d := densityCoordinates.symm.trans
    (R.symm.toContinuousLinearEquiv.trans densityCoordinates)
  let A := ShellField.conjugateContinuousLinearMap (matTranspose (densityMatrix R))
  have he : (densityRotateShell R f).val.1 = A ∘ f.val.1 ∘ L := by
    funext x
    obtain ⟨y, rfl⟩ := densityCoordinates.surjective x
    rw [densityRotateShell_value]
    change _ = (densityMatrix R).transpose.transpose * f.val.1 (L (densityCoordinates y)) * _
    rw [Matrix.transpose_transpose]
    simp only [L, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [he]
  exact ⟨A.contDiff.comp (hf.comp L.contDiff),
    (hfc.comp_homeomorph L.toHomeomorph).comp_left (map_zero A)⟩

/-- Translating a smooth compactly supported shell preserves smoothness and compact support. -/
theorem densityTranslateShell_smooth_compact (y : Vec d) (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1) :
    ContDiff ℝ (⊤ : ℕ∞) (ShellField.translate y f).val.1 ∧
      HasCompactSupport (ShellField.translate y f).val.1 :=
  ⟨hf.comp (contDiff_id.add contDiff_const), hfc.comp_homeomorph (Homeomorph.addRight y)⟩

/-- Column divergence commutes with translation of a shell. -/
theorem densityTranslateShell_div (y : Vec d) (f : ShellField d) (x : Vec d) :
    sopathDiv (ShellField.translate y f).val.1 x = sopathDiv f.val.1 (x + y) := by
  funext j
  simp only [sopathDiv_shell_apply, ShellField.translate_deriv]

private theorem density_contract_rotation (A : Mat d)
    (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ) (D : Vec d →L[ℝ] Mat d) (j : Fin d) :
    (∑ i, (A * D (A.transpose *ᵥ Pi.single i 1) * A.transpose) i j) =
      (A *ᵥ (fun k ↦ ∑ l, D (Pi.single l 1) l k)) j := by
  classical
  have he (i : Fin d) :
      A.transpose *ᵥ Pi.single i 1 = ∑ l, A i l • (Pi.single l 1 : Vec d) := by
    funext l
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  have hD (i l k : Fin d) :
      D (A.transpose *ᵥ Pi.single i 1) l k = ∑ m, A i m * D (Pi.single m 1) l k := by
    simp only [he, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have horth (k l : Fin d) : ∑ i, A i k * A i l = if k = l then 1 else 0 := by
    have H := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hA) k) l
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using H
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hD, Matrix.mulVec, dotProduct]
  calc
    _ = ∑ k, A j k * ∑ l, ∑ m, (∑ i, A i l * A i m) * D (Pi.single m 1) l k := by
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, mul_comm]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul, mul_assoc]
    _ = _ := by simp [horth]

/-- Column divergence is equivariant under orthogonal rotation of a shell. -/
theorem densityRotateShell_div (R : E ≃ₗᵢ[ℝ] E) (f : ShellField d) (x : E) :
    densityCoordinates.symm (sopathDiv (densityRotateShell R f).val.1 (densityCoordinates x)) =
      R (densityCoordinates.symm (sopathDiv f.val.1 (densityCoordinates (R.symm x)))) := by
  apply densityCoordinates.injective
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [← densityMatrix_mulVec R]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  funext j
  rw [sopathDiv_shell_apply]
  let A := densityMatrix R
  let L := ShellField.matVecContinuousLinearMap A.transpose
  let T := ShellField.conjugateContinuousLinearMap A.transpose
  have hx : L (densityCoordinates x) = densityCoordinates (R.symm x) :=
    densityMatrix_transpose_mulVec R x
  have hd : (densityRotateShell R f).deriv (densityCoordinates x) =
      T.comp ((f.deriv (densityCoordinates (R.symm x))).comp L) := by
    have h₁ := (densityRotateShell R f).hasFDerivAt (densityCoordinates x)
    have h₂ := T.hasFDerivAt.comp (densityCoordinates x)
      ((f.hasFDerivAt (L (densityCoordinates x))).comp (densityCoordinates x) L.hasFDerivAt)
    rw [← hx]
    exact h₁.unique h₂
  rw [hd]
  have hv (i : Fin d) : (T.comp ((f.deriv (densityCoordinates (R.symm x))).comp L))
      (Pi.single i 1) = A * f.deriv (densityCoordinates (R.symm x))
        (A.transpose *ᵥ Pi.single i 1) * A.transpose := by
    change A.transpose.transpose * _ * A.transpose = _
    rw [Matrix.transpose_transpose]
    rfl
  simp_rw [hv]
  rw [density_contract_rotation A (densityMatrix_orthogonal R)]
  simp_rw [← sopathDiv_shell_apply]
  rfl

end QuenchedIntermittency.Gaussian
