module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-! # Vector–matrix and entrywise norm bounds in `EuclideanSpace`

Two elementary facts for the Jacobian step bounds: a vector `v` with `v_j = ∑_m z_m e_{(m,j)}` has
`‖v‖ ≤ ‖z‖ ‖e‖`, and the `2(r+1)`-th power of the `L²` norm of a vector is at most `n^r` times the
sum of the `2(r+1)`-th powers of its `n` entries (also for lower integrals).
-/

public section

open Finset
open scoped ENNReal

namespace MatrixChaos

/-- A linear map on `EuclideanSpace` in coordinates: `(L v)_b = ∑_m v_m (L e_m)_b`. -/
theorem jacHalf_clm_apply {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (b : Fin d) :
    L v b = ∑ m, v m * L (EuclideanSpace.single m 1) b := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp [map_sum, WithLp.ofLp_sum]

/-- `‖v‖ ≤ ‖z‖ ‖e‖` for `v_j = ∑_m z_m e_{(m,j)}` (Cauchy–Schwarz). -/
theorem jacHalf_norm_le {d : ℕ} (v z : EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d × Fin d)) (hv : ∀ j, v j = ∑ m, z m * e (m, j)) :
    ‖v‖ ≤ ‖z‖ * ‖e‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  simp only [Real.norm_eq_abs, sq_abs]
  refine sum_le_sum fun j _ => ?_
  rw [hv j]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The entrywise bound for the `2(r+1)`-th power of an `L²` norm. -/
theorem jacHalf_enorm_pow_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) (r : ℕ) :
    ‖x‖ₑ ^ (2 * (r + 1)) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ r) *
      ∑ i, ‖x i‖ₑ ^ (2 * (r + 1)) := by
  have h : ‖x‖ ^ (2 * (r + 1)) ≤ (Fintype.card ι : ℝ) ^ r * ∑ i, ‖x i‖ ^ (2 * (r + 1)) := by
    have h2 := pow_sum_le_card_mul_sum_pow (s := (univ : Finset ι)) (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => sq_nonneg _) r
    rw [card_univ, ← EuclideanSpace.norm_sq_eq, ← pow_mul] at h2
    simpa only [← pow_mul] using h2
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  calc _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ r * ∑ i, ‖x i‖ ^ (2 * (r + 1))) :=
        ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

end MatrixChaos
