module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Symmetry of products of real symmetric matrix exponentials -/

public section

open Matrix NormedSpace

namespace MatrixChaos.Commutator

private theorem commutes_with_diagonal_of_commutes_with_exp {n : Type*}
    [Fintype n] [DecidableEq n] (a : n → ℝ) (B : Matrix n n ℝ)
    (h : Commute (exp (diagonal a)) B) : Commute (diagonal a) B := by
  rw [Matrix.exp_diagonal] at h
  change diagonal a * B = B * diagonal a
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hij : a i = a j
  · rw [hij, mul_comm]
  · have he := congrArg (fun M : Matrix n n ℝ => M i j) h.eq
    simp only [diagonal_mul, mul_diagonal, Pi.coe_exp, ← Real.exp_eq_exp_ℝ] at he
    have hz : (Real.exp (a i) - Real.exp (a j)) * B i j = 0 := by
      rw [sub_mul, mul_comm (Real.exp (a j)), he, sub_self]
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Real.exp_injective.ne hij)),
      mul_zero, zero_mul]

/-- A matrix that commutes with the exponential of a real symmetric matrix commutes with
the original matrix. Real exponentiation preserves equality classes of eigenvalues. -/
private theorem commute_of_commute_exp_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (h : Commute (exp A) B) : Commute A B := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hH.eigenvectorUnitary
  have he : A = e (diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := hH.spectral_theorem
  have hexp (M : Matrix n n ℝ) : exp (e M) = e (exp M) := by
    open scoped Matrix.Norms.Operator in
    exact (NormedSpace.map_exp e (by
      change Continuous (fun X : Matrix n n ℝ =>
        (hH.eigenvectorUnitary : Matrix n n ℝ) * X * (star hH.eigenvectorUnitary : Matrix n n ℝ))
      fun_prop) M).symm
  rw [he, hexp] at h
  have h' := h.map e.symm
  rw [e.symm_apply_apply] at h'
  rw [he]
  simpa only [e.apply_symm_apply] using
    (commutes_with_diagonal_of_commutes_with_exp _ (e.symm B) h').map e

/-- Symmetry of the product of exponentials forces the symmetric exponents to commute. -/
theorem commute_of_isSymm_exp_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : (exp A * exp B).IsSymm) : Commute A B := by
  have he : Commute (exp A) (exp B) :=
    h.symm.trans (by rw [transpose_mul, hA.exp, hB.exp])
  exact (commute_of_commute_exp_of_isSymm hB
    (commute_of_commute_exp_of_isSymm hA he).symm).symm

end MatrixChaos.Commutator
