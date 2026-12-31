module

public import MatrixChaos.Composition.Kunita.Back.Grid

/-! # Small facts for the backward sums

The sum `fieldStochSum` is odd in the field, and the steps of the reversed grid have length
`(t - s)/N`.
-/

public section

open Finset Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {s t : ℝ≥0} {N : ℕ}

/-- The sum `fieldStochSum` is odd in the field. -/
theorem fieldStochSum_neg {E V : Type*} [AddCommGroup V] [Module ℝ V] (θ : ℝ) (c : ℝ≥0 → ℝ)
    (F : ℝ≥0 → Ω → E → V) (X : ℝ≥0 → Ω → E) (a b : ℝ≥0) (ω : Ω) :
    fieldStochSum θ c (fun u ω y => -F u ω y) X a b N ω = -fieldStochSum θ c F X a b N ω := by
  unfold fieldStochSum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← smul_neg]
  congr 1
  module

/-- Consecutive points of the reversed grid differ by `(t - s)/N`. -/
theorem kunitaBack_sub_sub_succ {j : ℕ} (hj : j < N) :
    t - kunitaGrid 0 (t - s) N j - (t - kunitaGrid 0 (t - s) N (j + 1)) = (t - s) / N := by
  rw [tsub_tsub_tsub_cancel_left ((kunitaGrid_le zero_le (Nat.succ_le_of_lt hj))
    |>.trans tsub_le_self), kunitaPartition_grid_succ_sub, tsub_zero]

end MatrixChaos
