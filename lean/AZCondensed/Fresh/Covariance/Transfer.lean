module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import AZCondensed.Fresh.Covariance.MomentComparison

/-! # Stability of the covariance contractions in L² -/

public section

open MeasureTheory Homogenization Matrix Book.Ch02
open scoped ENNReal Matrix.Norms.L2Operator

namespace AZCondensed.Fresh.Covariance

/-- The two directional quadratic moments change by at most their L²
comparison bound, with the dimension factor from the scalar contraction. -/
theorem abs_integral_transpose_contractions_sub_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → Mat d} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (η : Vec d) (hη : vecNormSq η = 1) :
    |(∫ ω, vecNormSq (matVecMul (A ω)ᵀ η) ∂μ) -
      ∫ ω, vecNormSq (matVecMul (B ω)ᵀ η) ∂μ| +
    |((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (A ω)ᵀ η) ^ 2 ∂μ) -
      ((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (B ω)ᵀ η) ^ 2 ∂μ)| ≤
    ((d : ℝ) + 3) * ((lpNorm A 2 μ + lpNorm B 2 μ) * lpNorm (A - B) 2 μ) := by
  let M : Mat d →ₗ[ℝ] Vec d := Matrix.vecMulBilin ℝ ℝ η
  let T : Mat d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((WithLp.linearEquiv 2 ℝ (Vec d)).symm.toLinearMap.comp M).toContinuousLinearMap
  let Q : Mat d →L[ℝ] ℝ := ((dotProductBilin ℝ ℝ η).comp M).toContinuousLinearMap
  have hM (D : Mat d) : M D = matVecMul Dᵀ η := (mulVec_transpose D η).symm
  have hη' : vecNorm η = 1 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg η) zero_le_one).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, hη, one_pow]
  have hT (D : Mat d) : ‖T D‖ = vecNorm (matVecMul Dᵀ η) := by
    change vecNorm (M D) = _
    rw [hM]
  have hTle (D : Mat d) : ‖T D‖ ≤ ‖D‖ := by
    rw [hT, ← matrixOperatorNorm_eq_l2_opNorm]
    have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm Dᵀ η
    rw [hη', mul_one, matrixOperatorNorm_eq_l2_opNorm, ← conjTranspose_eq_transpose_of_trivial,
      l2_opNorm_conjTranspose, ← matrixOperatorNorm_eq_l2_opNorm] at h
    exact h
  have hQ (D : Mat d) : Q D = vecDot η (matVecMul Dᵀ η) := by
    change vecDot η (M D) = _
    rw [hM]
  have hQle (D : Mat d) : ‖Q D‖ ≤ ‖D‖ := by
    rw [Real.norm_eq_abs, hQ, ← matrixOperatorNorm_eq_l2_opNorm]
    have h := abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq Dᵀ η
    rw [hη, mul_one, matrixOperatorNorm_eq_l2_opNorm, ← conjTranspose_eq_transpose_of_trivial,
      l2_opNorm_conjTranspose, ← matrixOperatorNorm_eq_l2_opNorm] at h
    exact h
  have ha := abs_integral_norm_sq_sub_le_of_contraction T hTle hA hB
  have hb := abs_integral_norm_sq_sub_le_of_contraction Q hQle hA hB
  simp_rw [hT, vecNorm_sq_eq_vecNormSq] at ha
  simp_rw [Real.norm_eq_abs, hQ, sq_abs] at hb
  have hdim : 0 ≤ (d : ℝ) + 2 := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hdim]
  exact (add_le_add ha (mul_le_mul_of_nonneg_left hb hdim)).trans_eq (by ring)

end AZCondensed.Fresh.Covariance
