module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # `tr(A²)` of a symmetric matrix

For `Aᵀ = A`: `tr(A²) = ∑ A_{ij}²` and `(e · A e)² ≤ tr(A²)` for a unit vector `e`
(the last inequality is used at `sections/11-pf-comparisons.tex:59`). -/

public section

open Matrix

namespace MatrixChaos.Comparisons

variable {d : ℕ}

theorem trace_sq_eq_sum_of_transpose_eq {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) :
    (A ^ 2).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [pow_two, Matrix.trace, diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [show A j i = A i j from congrFun (congrFun hA i) j]

theorem directional_sq_le_trace_sq {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) : (e ⬝ᵥ (A *ᵥ e)) ^ 2 ≤ (A ^ 2).trace := by
  have he' : ∑ i, e i ^ 2 = 1 := by simpa only [dotProduct, pow_two] using he
  calc
    _ ≤ (∑ i, e i ^ 2) * ∑ i, (A *ᵥ e) i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ i, (A *ᵥ e) i ^ 2 := by rw [he', one_mul]
    _ ≤ ∑ i, ∑ j, A i j ^ 2 := Finset.sum_le_sum fun i _ => by
      simpa only [mulVec, dotProduct, he', mul_one] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) e)
    _ = _ := (trace_sq_eq_sum_of_transpose_eq hA).symm

end MatrixChaos.Comparisons
