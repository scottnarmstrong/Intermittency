module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The Frobenius norm is invariant under orthogonal conjugation

`sections/06-pf-brownian.tex:47`: `|Oᵗ M O| = |M|` for orthogonal `O`.
-/

public section

open Matrix

namespace MatrixChaos

variable {d : ℕ}

private theorem frobNorm_sq_eq_trace (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm M ^ 2 = (Mᵀ * M).trace := by
  rw [frobNorm_sq_eq_sum_entries, trace]
  simp only [diag_apply, mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

/-- `|Oᵗ M O| = |M|` for `O` orthogonal. -/
theorem frobNorm_conj_orth {O : Matrix (Fin d) (Fin d) ℝ} (hO : O ∈ orthogonalGroup (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : frobNorm (Oᵀ * M * O) = frobNorm M := by
  have h1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hO
  have h2 := (mem_orthogonalGroup_iff (Fin d) ℝ).1 hO
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).1 ?_
  rw [frobNorm_sq_eq_trace, frobNorm_sq_eq_trace]
  have e : (Oᵀ * M * O)ᵀ * (Oᵀ * M * O) = Oᵀ * (Mᵀ * M) * O := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc O Oᵀ, h2, Matrix.one_mul]
  rw [e, trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

end MatrixChaos
