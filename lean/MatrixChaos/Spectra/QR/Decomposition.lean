module

public import MatrixChaos.Spectra.Flow
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # The triangular factor of the Gram–Schmidt frame -/

public section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace

namespace MatrixChaos

variable {d : ℕ}

private theorem qr_columns_linearIndependent (G : Matrix (Fin d) (Fin d) ℝ)
    (hG : G.det ≠ 0) : LinearIndependent ℝ (WithLp.toLp 2 ∘ G.col) :=
  (Matrix.linearIndependent_cols_of_det_ne_zero hG).map'
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective)

private theorem qr_coefficient_eq_inner (G : Matrix (Fin d) (Fin d) ℝ)
    (hG : G.det ≠ 0) (i j : Fin d) :
    ((qrFrame G hG)ᵀ * G) i j =
      ⟪gramSchmidtNormed ℝ (WithLp.toLp 2 ∘ G.col) i, WithLp.toLp 2 (G.col j)⟫_ℝ := by
  simp only [qrFrame, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, Matrix.col]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The factor obtained by applying the transpose of the QR frame to the columns is
upper triangular with the prescribed positive diagonal. -/
theorem qrFrame_transpose_mul_spec (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.det ≠ 0) :
    let R := (qrFrame G hG)ᵀ * G
    G = qrFrame G hG * R ∧ R.IsUpperTriangular ∧
      ∀ i, R i i = Real.exp (qrLog G hG i) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1
      (qrFrame_mem_orthogonalGroup G hG), Matrix.one_mul]
  · intro i j hji
    rw [qr_coefficient_eq_inner, gramSchmidtNormed, real_inner_smul_left]
    exact mul_eq_zero_of_right _ (gramSchmidt_inv_triangular ℝ _ hji)
  · intro i
    let f : Fin d → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ∘ G.col
    let u := gramSchmidt ℝ f i
    have hu : 0 < ‖u‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i
      (qr_columns_linearIndependent G hG))
    have hinner : ⟪u, f i⟫_ℝ = ‖u‖ ^ 2 := by
      conv_lhs => rw [gramSchmidt_def'' ℝ f i]
      rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ f
        (ne_of_gt (Finset.mem_Iio.mp hj) : i ≠ j), mul_zero]
    rw [qr_coefficient_eq_inner]
    change ⟪‖u‖⁻¹ • u, f i⟫_ℝ = Real.exp (Real.log ‖u‖)
    rw [real_inner_smul_left, hinner, Real.exp_log hu, pow_two, inv_mul_eq_div,
      mul_div_cancel_right₀ _ hu.ne']

end MatrixChaos
