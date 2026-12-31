module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Splitting the square root of the weighted inverse ellipticities

The countable summation in AZ §7, line 326.
-/

public section

open scoped ENNReal

namespace AnomalousScaling.Root

private theorem root_half_rpow_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem root_half_rpow_add_le (x y : ℝ≥0∞) :
    (x + y) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  have h2 (z : ℝ≥0∞) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := ENNReal.rpow_natCast z 2
  simp only [h2, root_half_rpow_sq, add_sq]
  rw [add_right_comm]
  exact le_self_add

private theorem root_half_rpow_tsum_le {ι : Type*} (X : ι → ℝ≥0∞) :
    (∑' i, X i) ^ (1 / 2 : ℝ) ≤ ∑' i, X i ^ (1 / 2 : ℝ) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  have h2 (z : ℝ≥0∞) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := ENNReal.rpow_natCast z 2
  simp only [h2, root_half_rpow_sq]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  calc
    ∑ i ∈ S, X i = ∑ i ∈ S, (X i ^ (1 / 2 : ℝ)) ^ 2 := by simp only [root_half_rpow_sq]
    _ ≤ (∑ i ∈ S, X i ^ (1 / 2 : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ zero_le
    _ ≤ _ := pow_le_pow_left' (ENNReal.sum_le_tsum S) 2

/-- If each level is bounded by the larger of its far and near maxima, times (K), then the
square root of one plus the weighted sum is bounded by the sum of their square-root costs. -/
theorem root_sqrt_weighted_split {ι : Type*} (w X far near : ι → ℝ≥0∞) (K : ℝ≥0∞)
    (hX : ∀ i, X i ≤ K * max (far i) (near i)) :
    (1 + ∑' i, w i * X i) ^ (1 / 2 : ℝ) ≤
      1 + K ^ (1 / 2 : ℝ) *
        ∑' i, w i ^ (1 / 2 : ℝ) * (far i ^ (1 / 2 : ℝ) + near i ^ (1 / 2 : ℝ)) := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine (root_half_rpow_add_le _ _).trans ?_
  rw [ENNReal.one_rpow]
  refine add_le_add_right ((root_half_rpow_tsum_le _).trans ?_) 1
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  calc
    _ ≤ (w i * (K * (far i + near i))) ^ (1 / 2 : ℝ) := by
      exact ENNReal.rpow_le_rpow
        (mul_le_mul_right ((hX i).trans (mul_le_mul_right
          (max_le le_self_add le_add_self) K)) (w i)) hh
    _ ≤ _ := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hh, mul_left_comm (K ^ (1 / 2 : ℝ))]
      exact mul_le_mul_right (mul_le_mul_right (root_half_rpow_add_le _ _) _) _

end AnomalousScaling.Root
