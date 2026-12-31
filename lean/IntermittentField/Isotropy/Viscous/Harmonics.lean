module

public import AnomalousScaling.Model.Core.Rotation
public import IntermittentField.Isotropy.Viscous.Growth
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.radialHarmonic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The three sectors of the isotropy corollary as `radialHarmonic`

`|y|²`, `y·Hy` (`tr H = 0`) and `|y|²(w·y)` are `radialHarmonic p h` with `(p, j) = (2, 0)`, `(2, 2)`,
`(3, 1)` for the spherical harmonics `1`, `θ·Hθ`, `w·θ` (`06:146`), and the values `A_d(2,0) = 1`,
`A_d(2,2) = 1 - dβ`, `A_d(3,1) = (d+4)/(d+2)` from the body of `angularEigenvalue`. -/

public section

open Homogenization MvPolynomial

namespace IntermittentField.Isotropy

variable {d : ℕ}

theorem vecDot_self_eq_one {η : Vec d} (hη : Book.Ch02.vecNorm η = 1) : vecDot η η = 1 := by
  have := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 η)
  simp only [Book.Ch02.vecNorm] at hη
  rw [hη] at this
  simpa [vecDot, sq_abs, ← sq] using this.symm

private theorem sq_euclidNorm (y : Vec d) : MatrixChaos.euclidNorm y ^ 2 = vecDot y y := by
  have : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  rw [MatrixChaos.euclidNorm, Real.sq_sqrt this]
  rfl

theorem isSphericalHarmonic_one : MatrixChaos.IsSphericalHarmonic (d := d) 0 (fun _ ↦ 1) :=
  ⟨1, by simpa using isHomogeneous_C (Fin d) (1 : ℝ), by simp, fun _ _ ↦ by simp⟩

theorem isSphericalHarmonic_dot (w : Vec d) :
    MatrixChaos.IsSphericalHarmonic 1 (fun θ ↦ vecDot w θ) := by
  refine ⟨∑ i, C (w i) * X i, ?_, ?_, fun y _ ↦ by simp [vecDot]⟩
  · exact IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ _
  · simp only [map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply]
    simp [apply_ite (pderiv _)]

theorem isSphericalHarmonic_quad (H : Mat d) (hH0 : Matrix.trace H = 0) :
    MatrixChaos.IsSphericalHarmonic 2 (fun θ ↦ vecDot θ (matVecMul H θ)) := by
  refine ⟨∑ i, ∑ k, C (H i k) * (X i * X k), ?_, ?_, fun y _ ↦ by
    simp only [vecDot, matVecMul, map_sum, map_mul, eval_C, eval_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring⟩
  · exact IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun k _ ↦
      ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ k)).C_mul _
  · have key : ∀ x x1 x2 : Fin d, C (H x1 x2) * ((if x2 = x then if x1 = x then (1 : MvPolynomial (Fin d) ℝ)
        else 0 else 0) + if x1 = x then if x2 = x then 1 else 0 else 0) =
        if x1 = x then (if x2 = x then C (2 * H x1 x2) else 0) else 0 := by
      intro x x1 x2
      by_cases h1 : x1 = x <;> by_cases h2 : x2 = x <;> simp [h1, h2, two_mul, mul_add]
    simp [Pi.single_apply, apply_ite (pderiv _)]
    simp only [key]
    simp
    rw [← Finset.mul_sum, ← map_sum]
    simp [show ∑ x, H x x = 0 from hH0]

private theorem vecDot_smul_smul (c : ℝ) (y z : Vec d) : vecDot (c • y) (c • z) = c * c * vecDot y z := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `|y|²` is `radialHarmonic 2 1`. -/
theorem radialHarmonic_two_zero :
    MatrixChaos.radialHarmonic (d := d) 2 (fun _ ↦ 1) = fun y ↦ vecDot y y := by
  funext y
  rw [MatrixChaos.radialHarmonic, mul_one, Real.rpow_two, sq_euclidNorm]

/-- `y·Hy` is `radialHarmonic 2 (θ·Hθ)`. -/
theorem radialHarmonic_two_two (H : Mat d) :
    MatrixChaos.radialHarmonic 2 (fun θ ↦ vecDot θ (matVecMul H θ)) =
      fun y ↦ vecDot y (matVecMul H y) := by
  funext y
  by_cases hy : y = 0
  · subst hy
    simp [MatrixChaos.radialHarmonic, MatrixChaos.euclidNorm, vecDot]
  have hH : ∀ (c : ℝ) (z : Vec d), matVecMul H (c • z) = c • matVecMul H z := fun c z ↦
    Matrix.mulVec_smul H c z
  have hn := (euclidNorm_pos hy).ne'
  rw [MatrixChaos.radialHarmonic, hH, vecDot_smul_smul, Real.rpow_two]
  have := sq_euclidNorm y
  field_simp

/-- `|y|²(w·y)` is `radialHarmonic 3 (w·θ)`. -/
theorem radialHarmonic_three_one (w : Vec d) :
    MatrixChaos.radialHarmonic 3 (fun θ ↦ vecDot w θ) = fun y ↦ vecDot y y * vecDot w y := by
  funext y
  by_cases hy : y = 0
  · subst hy
    simp [MatrixChaos.radialHarmonic, MatrixChaos.euclidNorm, vecDot]
  have hn := (euclidNorm_pos hy).ne'
  have h1 : vecDot w ((MatrixChaos.euclidNorm y)⁻¹ • y) = (MatrixChaos.euclidNorm y)⁻¹ * vecDot w y := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [MatrixChaos.radialHarmonic, h1, ← sq_euclidNorm y, Real.rpow_ofNat]
  field_simp

theorem angularEigenvalue_two_zero (hd : 2 ≤ d) : MatrixChaos.angularEigenvalue d 2 0 = 1 := by
  have : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  simp only [MatrixChaos.angularEigenvalue]
  field_simp
  ring

theorem angularEigenvalue_two_two (hd : 2 ≤ d) :
    MatrixChaos.angularEigenvalue d 2 2 - 1 = -(d * ((d + 1) / ((d - 1) * (d + 2)))) := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  simp only [MatrixChaos.angularEigenvalue]
  push_cast
  field_simp
  ring

theorem angularEigenvalue_three_one (hd : 2 ≤ d) :
    MatrixChaos.angularEigenvalue d 3 1 - 3 / 2 = -((d - 2) / (2 * (d + 2))) := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  simp only [MatrixChaos.angularEigenvalue]
  push_cast
  field_simp
  ring

end IntermittentField.Isotropy
