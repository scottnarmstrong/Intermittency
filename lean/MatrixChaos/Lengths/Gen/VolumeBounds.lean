module

public import MatrixChaos.Frozen.Defs.wedgeNorm
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Ring

/-! # Bounds for the image of an orthonormal frame

The eigenvalues of its Gram matrix are bounded by the squared Frobenius norm
of the matrix and bounded below using the squared Frobenius norm of the inverse.
-/

public section

open Matrix

namespace MatrixChaos.Lengths

variable {d k : ℕ}

private theorem mulVec_dot_self_le (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ frobNorm M ^ 2 * (v ⬝ᵥ v) := by
  rw [frobNorm_sq_eq_sum_entries, Finset.sum_mul]
  simp only [dotProduct, mulVec, ← pow_two]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v

private theorem dotProduct_gram (X : Matrix (Fin d) (Fin k) ℝ) (x : Fin k → ℝ) :
    x ⬝ᵥ (Xᵀ * X) *ᵥ x = (X *ᵥ x) ⬝ᵥ (X *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

private theorem wedgeNorm_eq_sqrt_det_gram (X : Matrix (Fin d) (Fin k) ℝ) :
    wedgeNorm X.col = Real.sqrt (Xᵀ * X).det := by
  unfold wedgeNorm
  rfl

private theorem eigenvector_dot_self (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian)
    (i : Fin k) : ((hA.eigenvectorBasis i : EuclideanSpace ℝ (Fin k)) : Fin k → ℝ) ⬝ᵥ
      ((hA.eigenvectorBasis i : EuclideanSpace ℝ (Fin k)) : Fin k → ℝ) = 1 := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
    (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i).trans (ite_eq_left rfl)

/-- The volume of a transformed orthonormal frame is bounded above by `‖M‖ᵏ`.
For invertible `M`, it is bounded below by the reciprocal of `‖M⁻¹‖ᵏ`.
Both norms here are Frobenius norms. -/
theorem wedgeNorm_mulVec_bounds (M : Matrix (Fin d) (Fin d) ℝ) (e : Fin k → Fin d → ℝ)
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    wedgeNorm (fun a => M *ᵥ e a) ≤ frobNorm M ^ k ∧
      (IsUnit M.det → 1 ≤ frobNorm M⁻¹ ^ k * wedgeNorm (fun a => M *ᵥ e a)) := by
  let E : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i a => e a i
  have hE : Eᵀ * E = 1 := by
    ext a b
    change e a ⬝ᵥ e b = (1 : Matrix (Fin k) (Fin k) ℝ) a b
    rw [Matrix.one_apply]
    exact he a b
  let X := M * E
  let A := Xᵀ * X
  have hA : A.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hcol : (fun a => M *ᵥ e a) = X.col := rfl
  have hdet : A.det = ∏ i, hA.1.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.1.det_eq_prod_eigenvalues
  have hw : wedgeNorm (fun a => M *ᵥ e a) = Real.sqrt A.det := by
    rw [hcol, wedgeNorm_eq_sqrt_det_gram]
  have hEig (i : Fin k) : hA.1.eigenvalues i ≤ frobNorm M ^ 2 ∧
      (IsUnit M.det → 1 ≤ frobNorm M⁻¹ ^ 2 * hA.1.eigenvalues i) := by
    let x := ⇑(hA.1.eigenvectorBasis i)
    have hx : x ⬝ᵥ x = 1 := eigenvector_dot_self A hA.1 i
    have hEx : (E *ᵥ x) ⬝ᵥ (E *ᵥ x) = 1 := by
      rw [← dotProduct_gram, hE, one_mulVec, hx]
    have hXx : (X *ᵥ x) ⬝ᵥ (X *ᵥ x) = hA.1.eigenvalues i := by
      rw [← dotProduct_gram, ← show A = Xᵀ * X from rfl, hA.1.mulVec_eigenvectorBasis i,
        dotProduct_smul, hx, smul_eq_mul, mul_one]
    constructor
    · rw [← hXx, show X = M * E from rfl, ← mulVec_mulVec]
      simpa only [hEx, mul_one] using mulVec_dot_self_le M (E *ᵥ x)
    · intro hM
      have hEX : M⁻¹ *ᵥ (X *ᵥ x) = E *ᵥ x := by
        rw [mulVec_mulVec, show X = M * E from rfl, ← Matrix.mul_assoc,
          nonsing_inv_mul _ hM, Matrix.one_mul]
      have H := mulVec_dot_self_le M⁻¹ (X *ᵥ x)
      rwa [hEX, hEx, hXx] at H
  constructor
  · rw [hw, hdet]
    calc
      _ ≤ Real.sqrt (∏ _ : Fin k, frobNorm M ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.prod_le_prod₀ (fun i _ => hA.eigenvalues_nonneg i) fun i _ => (hEig i).1
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 k,
          pow_mul, Real.sqrt_sq (pow_nonneg (frobNorm_nonneg _) _)]
  · intro hM
    have hprod : 1 ≤ (∏ _ : Fin k, frobNorm M⁻¹ ^ 2) * ∏ i, hA.1.eigenvalues i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.one_le_prod₀ fun i _ => (hEig i).2 hM
    have hsq :
        (frobNorm M⁻¹ ^ k * wedgeNorm (fun a => M *ᵥ e a)) ^ 2 =
          (∏ _ : Fin k, frobNorm M⁻¹ ^ 2) * ∏ i, hA.1.eigenvalues i := by
      rw [hw, mul_pow, Real.sq_sqrt hA.det_nonneg, hdet, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm k 2]
    have hnon : 0 ≤ frobNorm M⁻¹ ^ k * wedgeNorm (fun a => M *ᵥ e a) :=
      mul_nonneg (pow_nonneg (frobNorm_nonneg _) _) (Real.sqrt_nonneg _)
    simpa only [← hsq, Real.sqrt_one, Real.sqrt_sq hnon] using Real.sqrt_le_sqrt hprod

/-- The adjugate bounds the Frobenius norm of the inverse by a polynomial
in the entries divided by the absolute determinant. -/
theorem frobNorm_inv_le_of_det (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm M⁻¹ ≤ |M.det|⁻¹ * (d * (Nat.factorial (d - 1) : ℝ) * frobNorm M ^ (d - 1)) := by
  cases d with
  | zero =>
    simp [frobNorm, frob]
  | succ n =>
    rw [Matrix.inv_def, Ring.inverse_eq_inv, frobNorm_smul_eq, abs_inv]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg _))
    let c := (Nat.factorial n : ℝ) * frobNorm M ^ n
    have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (frobNorm_nonneg _) _)
    have hentry (i j : Fin (n + 1)) : |M.adjugate i j| ≤ c := by
      rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      simpa only [AbsoluteValue.abs_apply, c, Fintype.card_fin, nsmul_eq_mul] using
        (Matrix.det_le (abv := AbsoluteValue.abs) (A := M.submatrix j.succAbove i.succAbove)
          fun a b => abs_apply_le_frobNorm M (j.succAbove a) (i.succAbove b))
    have hsq : frobNorm M.adjugate ^ 2 ≤ ((n + 1 : ℕ) * c) ^ 2 := by
      rw [frobNorm_sq_eq_sum_entries]
      calc
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), c ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
    simpa only [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc),
      c, mul_assoc, Nat.add_sub_cancel] using Real.sqrt_le_sqrt hsq

end MatrixChaos.Lengths
