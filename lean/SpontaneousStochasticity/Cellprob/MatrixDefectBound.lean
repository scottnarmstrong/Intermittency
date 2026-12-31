module

public import SpontaneousStochasticity.Cellprob.MatrixNorm
public import Homogenization.Book.Ch02.HomogenizationError
public import Homogenization.Ambient.ScalarMatrix
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import SpontaneousStochasticity.Cellpair.Gauge

/-! # The cell matrix bound from the normalized response -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02

private theorem cellprob_starred_quadratic_nonneg {d : ℕ} (U : Domain d)
    (a : CoeffOn U) (P : BlockVec d) :
    0 ≤ blockVecDot P (blockMatVecMul (Book.Ch02.coarseStarredBlockMatrixInv U a) P) := by
  by_cases h : P = 0
  · simp [h, blockVecDot, vecDot]
  · exact ((blockCoarseMatrixTheory U a).starred_inverse_posDef P h).le

/-- On the comparator's unit ellipsoid, formula (2.37) bounds the
full coarse quadratic form by two plus twice the normalized response. -/
theorem cellCoarse_quadratic_le_normalizedResponse {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (a : TriadicCoeffFamily d) {sigma : ℝ} (hs : 0 < sigma)
    (P : BlockVec d)
    (hP : blockVecDot P (blockMatVecMul (constantBlockMatrix (scalarMatrix (d := d) sigma)) P) = 1) :
    blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix (cubeDomain Q) (a.coeffOn Q)) P) ≤
      2 + 2 * normalizedBlockResponseMax Q a (scalarMatrix (d := d) sigma) := by
  let R := blockMatVecMul (constantBlockMatrix (scalarMatrix (d := d) sigma)) P
  have hm := normalizedBlockResponseValueSet_mem_of_constantBlockQuadratic_eq_one
    Q a (isEllipticMatrix_scalarMatrix hs) P hP
  have hj : doubledResponseJ (cubeDomain Q) (a.coeffOn Q) P R ≤
      normalizedBlockResponseMax Q a (scalarMatrix (d := d) sigma) :=
    le_csSup (normalizedBlockResponseValueSet_bddAbove_of_mem_descendantsAtScale
      (a := a) (Q := Q) (R := Q) (k := Q.scale) (scalarMatrix (d := d) sigma) (by simp)) hm
  rw [(blockCoarseMatrixTheory (cubeDomain Q) (a.coeffOn Q)).doubled_response_splitting, hP] at hj
  linarith only [hj, cellprob_starred_quadratic_nonneg (cubeDomain Q) (a.coeffOn Q) R]

/-- Undo the ellipsoid normalization at the cost of the maximum of the two
scalar comparator blocks. -/
theorem cellCoarse_norm_le_normalizedResponse {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (a : TriadicCoeffFamily d) {sigma : ℝ} (hs : 0 < sigma) :
    ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain Q) (a.coeffOn Q))‖ ≤
      (2 + 2 * normalizedBlockResponseMax Q a (scalarMatrix (d := d) sigma)) *
        max sigma sigma⁻¹ := by
  let A := Book.Ch02.coarseBlockMatrix (cubeDomain Q) (a.coeffOn Q)
  let A₀ := constantBlockMatrix (scalarMatrix (d := d) sigma)
  let C := 2 + 2 * normalizedBlockResponseMax Q a (scalarMatrix (d := d) sigma)
  let S := max sigma sigma⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity [normalizedBlockResponseMax_nonneg Q a (scalarMatrix sigma)]
  have hS : 0 ≤ S := hs.le.trans (le_max_left _ _)
  apply cellCoarse_opNorm_le_of_quadratic_le _ _ (mul_nonneg hC hS)
  intro P
  let B := blockVecDot P (blockMatVecMul A₀ P)
  have he : B = sigma * vecNormSq P.1 + sigma⁻¹ * vecNormSq P.2 := by
    rcases P with ⟨p, q⟩
    change blockVecDot (p, q) (blockMatVecMul
      (constantBlockMatrix (scalarMatrix (d := d) sigma)) (p, q)) = _
    rw [constantBlockMatrix_scalarMatrix hs]
    exact blockVecDot_blockMatVecMul_blockDiag_smul_one sigma sigma⁻¹ p q
  have hB : B ≤ S * blockVecDot P P := by
    rw [he, blockVecDot, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecNormSq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (vecNormSq_nonneg _))
  by_cases hP : P = 0
  · simp [hP, blockVecDot, vecDot]
  have hB0 : 0 < B := by
    have H := constantFullBlockMatrix_posDef_of_isEllipticMatrix (a0 := scalarMatrix (d := d) sigma)
      (isEllipticMatrix_scalarMatrix hs)
    have hvec : toFullBlockVec P ≠ 0 := by
      intro hz
      apply hP
      have hzero : ofFullBlockVec (0 : FullBlockVec d) = 0 := by ext <;> rfl
      simpa only [ofFullBlockVec_toFullBlockVec, hzero] using congrArg ofFullBlockVec hz
    have h := H.dotProduct_mulVec_pos hvec
    change 0 < B
    change 0 < dotProduct (toFullBlockVec P) (Matrix.mulVec (toFullBlockMat A₀) (toFullBlockVec P)) at h
    rwa [← toFullBlockVec_blockMatVecMul,
      dotProduct_toFullBlockVec] at h
  let t := (Real.sqrt B)⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hB0)
  have hcancel : t ^ 2 * B = 1 := by
    rw [show t = (Real.sqrt B)⁻¹ from rfl, inv_pow, Real.sq_sqrt hB0.le, inv_mul_cancel₀ hB0.ne']
  have hz : blockVecDot (t • P) (blockMatVecMul A₀ (t • P)) = 1 := by
    rw [blockMatVecMul_smul, blockVecDot_smul_left, blockVecDot_smul_right,
      ← mul_assoc, ← pow_two]
    exact hcancel
  have h := cellCoarse_quadratic_le_normalizedResponse Q a hs (t • P) hz
  change blockVecDot (t • P) (blockMatVecMul A (t • P)) ≤ C at h
  rw [blockMatVecMul_smul, blockVecDot_smul_left, blockVecDot_smul_right,
    ← mul_assoc, ← pow_two] at h
  have hq : blockVecDot P (blockMatVecMul A P) ≤ C * B := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    rwa [mul_left_comm (t ^ 2) C, hcancel, mul_one]
  exact hq.trans ((mul_le_mul_of_nonneg_left hB hC).trans_eq (mul_assoc _ _ _).symm)

private theorem blockVecDot_transpose_left {d : ℕ} (S : BlockMat d) (P R : BlockVec d) :
    blockVecDot P (blockMatVecMul (blockMatTranspose S) R) =
      blockVecDot (blockMatVecMul S P) R := by
  rcases P with ⟨p, q⟩
  rcases R with ⟨x, y⟩
  simp only [blockVecDot, blockMatVecMul_fst, blockMatVecMul_snd, blockMatTranspose,
    vecDot_add_right, vecDot_add_left, vecDot_matVecMul_transpose]
  abel

/-- Restoring a constant gauge multiplies the full matrix norm by at most
the squared norm bound of the shear. -/
theorem cellCoarse_norm_le_add_const_skew {d : ℕ} {U : Domain d}
    {a b : CoeffOn U} {c : Mat d} (hc : matTranspose c = -c)
    (hab : ∀ x, b.toCoeffField x = a.toCoeffField x + c) :
    ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U b)‖ ≤
      (1 + matrixNorm c) ^ 2 * ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ := by
  let A := Book.Ch02.coarseBlockMatrix U a
  let S := blockG (-c)
  let T := HilbertBlockVec.applyBlockMat S
  have hS : ‖T‖ ≤ 1 + matrixNorm c := Cellpair.cellpair_opNorm_blockG_le c
  apply cellCoarse_opNorm_le_of_quadratic_le U b (by positivity)
  intro P
  rw [Cellpair.cellpair_coarseBlockMatrix_add_const_skew hc hab,
    blockMatVecMul_blockMatMul, blockMatVecMul_blockMatMul, blockVecDot_transpose_left]
  have h := cellCoarse_quadratic_le_opNorm U a (blockMatVecMul S P)
  have hnorm : blockVecDot (blockMatVecMul S P) (blockMatVecMul S P) ≤
      (1 + matrixNorm c) ^ 2 * blockVecDot P P := by
    have heq := HilbertBlockVec.applyBlockMat_apply S (HilbertBlockVec.ofBlockVec P)
    rw [HilbertBlockVec.toBlockVec_ofBlockVec] at heq
    rw [← HilbertBlockVec.norm_sq_ofBlockVec, ← HilbertBlockVec.norm_sq_ofBlockVec, ← heq]
    have he := (T.le_opNorm (HilbertBlockVec.ofBlockVec P)).trans
      (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (mul_pow _ _ _)
  exact h.trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (by ring))

end SpontaneousStochasticity.Cellprob
