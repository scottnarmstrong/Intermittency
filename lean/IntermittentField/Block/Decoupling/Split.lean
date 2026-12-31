module

public import AnomalousScaling.Block.Block.Matrix

/-! # Splitting a decoupling test by its weights

Used with AZ Theorem 3.18, generalized (`AnomalousScaling.coarse_slope_decoupling_indep`).
-/

public section

open Homogenization
open AnomalousScaling.Block

namespace IntermittentField

/-- A test bounded by the total weight splits into tests bounded by the individual weights. -/
theorem t318_split {d : ℕ} {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∀ k, 0 < v k) {E : ℝ}
    {X : Mat d} (hX : Book.Ch02.matrixOperatorNorm X ≤ E * ∑ k, v k) (k : ι) :
    Book.Ch02.matrixOperatorNorm ((v k / ∑ k, v k) • X) ≤ E * v k := by
  have hV : 0 < ∑ k, v k := Finset.sum_pos (fun j _ ↦ hv j) ⟨k, Finset.mem_univ k⟩
  have hk := div_nonneg (hv k).le hV.le
  rw [blk_matrixOperatorNorm_smul, abs_of_nonneg hk]
  calc
    _ ≤ (v k / ∑ j, v j) * (E * ∑ j, v j) := mul_le_mul_of_nonneg_left hX hk
    _ = E * v k := by field_simp

/-- The pieces of a test add up to the test when the weight index is nonempty. -/
theorem t318_split_sum {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ}
    (hv : ∀ k, 0 < v k) (X : Mat d) : ∑ k, (v k / ∑ j, v j) • X = X := by
  have hV : 0 < ∑ k, v k := Finset.sum_pos (fun k _ ↦ hv k) Finset.univ_nonempty
  rw [← Finset.sum_smul, ← Finset.sum_div, div_self hV.ne', one_smul]

end IntermittentField
