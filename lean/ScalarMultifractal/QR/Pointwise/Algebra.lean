module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.LinearAlgebra.Matrix.Block
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Spectra.QR.Algebra

/-! # The QR factors of one invertible matrix (Lemma 9.2)

Source: `sections/09-thin.tex:24-34` and `:56`. For an invertible `X = U R`, `U = qrFrame X`,
`R = Uᵗ X` (`MatrixChaos.qrFrame_transpose_mul_spec`): the factorization is unique, the factors of a
product `B X` restart from `B U`, and `e^{max λ} ≤ σ₁(X) = σ₁(R) ≤ |R|_F`. -/

public section

open Matrix MatrixChaos

namespace ScalarMultifractal.QR.Pointwise

variable {d : ℕ}

/-- Uniqueness of the QR decomposition: the frame of `Q R` is `Q`, for `Q` orthogonal and `R` upper
triangular with positive diagonal. -/
theorem qrFrame_mul_eq {Q R : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ orthogonalGroup (Fin d) ℝ)
    (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i) (hdet : (Q * R).det ≠ 0) :
    qrFrame (Q * R) hdet = Q := by
  obtain ⟨-, hR', hdiag⟩ := qrFrame_transpose_mul_spec (Q * R) hdet
  have hO := qrFrame_mem_orthogonalGroup (Q * R) hdet
  set O := qrFrame (Q * R) hdet
  have hS : Oᵀ * Q ∈ orthogonalGroup (Fin d) ℝ :=
    mul_mem (transpose_mem_unitaryGroup_iff.mpr hO) hQ
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h => hdet (by rw [det_mul, h, mul_zero])
  let : Invertible R := invertibleOfIsUnitDet R hRu
  have hST : (Oᵀ * Q).IsUpperTriangular := by
    have h : Oᵀ * Q = Oᵀ * (Q * R) * R⁻¹ := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hRu]
    rw [h]
    exact hR'.mul (blockTriangular_inv_of_blockTriangular hR)
  have h1 (i : Fin d) : (Oᵀ * Q) i i = 1 := by
    have h := hdiag i
    rw [← Matrix.mul_assoc, qr_triangular_mul_diagonal hST hR,
      qrLog_eq_log_diagonal hQ hR hpos hdet, Real.exp_log (hpos i)] at h
    exact mul_right_cancel₀ (hpos i).ne' (h.trans (one_mul _).symm)
  have hone : Oᵀ * Q = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [h1, one_apply_eq]
    · have hcol := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin d) ℝ).1 hS) j) j
      rw [Matrix.mul_apply, one_apply_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        transpose_apply, h1, mul_one, add_eq_left] at hcol
      rw [one_apply_ne hij]
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_self_nonneg ((Oᵀ * Q) k j)).1 hcol i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩))
  rw [← Matrix.mul_one O, ← hone, ← Matrix.mul_assoc,
    (mem_orthogonalGroup_iff (Fin d) ℝ).1 hO, Matrix.one_mul]

/-- Restart of the orthogonal factor: the frame of `B X` is the frame of `B U`, `U` the frame of
`X`. The log-diagonals satisfy `MatrixChaos.qrLog_mul`. -/
theorem qrFrame_mul (B X : Matrix (Fin d) (Fin d) ℝ) (hX : X.det ≠ 0) (hBX : (B * X).det ≠ 0)
    (hBU : (B * qrFrame X hX).det ≠ 0) :
    qrFrame (B * X) hBX = qrFrame (B * qrFrame X hX) hBU := by
  obtain ⟨hXe, hR, hr⟩ := qrFrame_transpose_mul_spec X hX
  obtain ⟨hBe, hS, hs⟩ := qrFrame_transpose_mul_spec (B * qrFrame X hX) hBU
  have he : B * X = qrFrame (B * qrFrame X hX) hBU *
      ((qrFrame (B * qrFrame X hX) hBU)ᵀ * (B * qrFrame X hX) * ((qrFrame X hX)ᵀ * X)) := by
    rw [← Matrix.mul_assoc, ← hBe, Matrix.mul_assoc, ← hXe]
  have h := qrFrame_mul_eq (qrFrame_mem_orthogonalGroup _ hBU) (hS.mul hR) (fun i => by
    rw [qr_triangular_mul_diagonal hS hR, hs, hr]
    positivity) (he ▸ hBX)
  rw [← h]
  congr 1

/-- Restart of the triangular factor: `R(B X) = R(B U) R(X)`, `U` the frame of `X`. With
`B = (F_s⁻¹ F_t)ᵗ` and `X = F_sᵗ` this is the factor `R_t R_s⁻¹` of the proof of Lemma 9.4. -/
theorem qrFactor_mul (B X : Matrix (Fin d) (Fin d) ℝ) (hX : X.det ≠ 0) (hBX : (B * X).det ≠ 0)
    (hBU : (B * qrFrame X hX).det ≠ 0) :
    (qrFrame (B * X) hBX)ᵀ * (B * X) =
      (qrFrame (B * qrFrame X hX) hBU)ᵀ * (B * qrFrame X hX) * ((qrFrame X hX)ᵀ * X) := by
  rw [qrFrame_mul B X hX hBX hBU, Matrix.mul_assoc, Matrix.mul_assoc B,
    ← (qrFrame_transpose_mul_spec X hX).1]

/-- The operator norm is at most the Frobenius norm. -/
theorem matrixOpNorm_le_frobNorm (A : Matrix (Fin d) (Fin d) ℝ) : matrixOpNorm A ≤ frobNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (frobNorm_nonneg A) (norm_nonneg v))
  rw [mul_pow, frobNorm_sq_eq_sum_entries, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  change (A i ⬝ᵥ v.ofLp) ^ 2 ≤ _
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (A i) v.ofLp

/-- The last display of Lemma 9.2: `e^{m(λ)} ≤ σ₁(X) = σ₁(R) ≤ |R|_F`, with `m(λ) = max_i λ_i`,
`λ` the log-diagonal and `R` the triangular factor of `X`. -/
theorem qr_norm_bounds [NeZero d] (X : Matrix (Fin d) (Fin d) ℝ) (hX : X.det ≠ 0) :
    Real.exp (Finset.univ.sup' Finset.univ_nonempty (qrLog X hX)) ≤ matrixOpNorm X ∧
      matrixOpNorm ((qrFrame X hX)ᵀ * X) = matrixOpNorm X ∧
      matrixOpNorm X ≤ frobNorm ((qrFrame X hX)ᵀ * X) := by
  have hO := transpose_mem_unitaryGroup_iff.mpr (qrFrame_mem_orthogonalGroup X hX)
  have hn : matrixOpNorm ((qrFrame X hX)ᵀ * X) = matrixOpNorm X := by
    have h := qr_matrixOpNorm_orthogonal_mul_mul X hO (one_mem _)
    rwa [Matrix.mul_one] at h
  refine ⟨?_, hn, hn ▸ matrixOpNorm_le_frobNorm _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qrLog X hX)
  rw [hi, ← (qrFrame_transpose_mul_spec X hX).2.2 i, ← hn]
  exact (le_abs_self _).trans (qr_abs_entry_le_matrixOpNorm _ i i)

end ScalarMultifractal.QR.Pointwise
