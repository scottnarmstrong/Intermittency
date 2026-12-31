module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # The orthogonal factor of the polar decomposition

`gramPolar A = A (AᵗA)^{-1/2}` for invertible `A` (and `1` otherwise) is orthogonal, and
`gramPolar A (c AᵗA)^{1/2} = √c A`: the matrix `O_t = e^{-κt/2} 𝐇_t P_t^{-1/2}` of the proof of
Proposition `p.bm.gram` (`sections/06-pf-brownian.tex:47`) is `gramPolar 𝐇_t`.
-/

public section
open Matrix
open scoped MatrixOrder

namespace MatrixChaos
variable {d : ℕ}

/-- The orthogonal factor `A (AᵗA)^{-1/2}` of the polar decomposition (`1` if `A` is singular). -/
@[expose] noncomputable def gramPolar (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if A.det = 0 then 1 else A * (CFC.sqrt (Aᵀ * A))⁻¹

theorem gram_transpose_mul_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Aᵀ * A := by
  rw [Matrix.nonneg_iff_posSemidef]
  simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self A

private theorem gram_sqrt_symm (A : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  have := (CFC.sqrt_nonneg A).isSelfAdjoint
  rwa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

/-- `√(AᵗA)` is invertible when `A` is. -/
theorem gram_isUnit_sqrt {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    IsUnit (CFC.sqrt (Aᵀ * A)).det := by
  have h := congrArg det (CFC.sqrt_mul_sqrt_self (Aᵀ * A) (gram_transpose_mul_nonneg A))
  rw [det_mul, det_mul, det_transpose] at h
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, mul_zero] at h
  exact mul_ne_zero hA hA h.symm

theorem gramPolar_orth (A : Matrix (Fin d) (Fin d) ℝ) : (gramPolar A)ᵀ * gramPolar A = 1 := by
  unfold gramPolar
  split_ifs with h
  · simp
  · have hu : IsUnit (CFC.sqrt (Aᵀ * A)).det := gram_isUnit_sqrt h
    have hss := CFC.sqrt_mul_sqrt_self _ (gram_transpose_mul_nonneg A)
    have hsy := gram_sqrt_symm (Aᵀ * A)
    generalize CFC.sqrt (Aᵀ * A) = s at hu hss hsy ⊢
    rw [transpose_mul, transpose_nonsing_inv, hsy, mul_assoc, ← mul_assoc Aᵀ, ← hss,
      ← mul_assoc s⁻¹, ← mul_assoc s⁻¹, nonsing_inv_mul _ hu, one_mul,
      mul_nonsing_inv _ hu]

theorem gramPolar_mul_sqrt {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    gramPolar A * CFC.sqrt (c • (Aᵀ * A)) = Real.sqrt c • A := by
  have hB := gram_transpose_mul_nonneg A
  have h1 : CFC.sqrt (c • (Aᵀ * A)) = Real.sqrt c • CFC.sqrt (Aᵀ * A) := by
    refine (CFC.sqrt_eq_iff _ _ (smul_nonneg hc hB) (smul_nonneg (Real.sqrt_nonneg c)
      (CFC.sqrt_nonneg _))).2 ?_
    rw [smul_mul_smul_comm, CFC.sqrt_mul_sqrt_self _ hB, Real.mul_self_sqrt hc]
  have hu : IsUnit (CFC.sqrt (Aᵀ * A)).det := gram_isUnit_sqrt hA
  rw [h1]
  simp only [gramPolar, hA, ↓reduceIte, Matrix.mul_smul, mul_assoc, nonsing_inv_mul _ hu, mul_one]

end MatrixChaos
