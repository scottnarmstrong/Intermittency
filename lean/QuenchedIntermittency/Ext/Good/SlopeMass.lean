module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Subquadratic moments of retained slopes

The ceiling argument in *The multifractal structure*, `06-pressure.tex` (windows below order two).
-/

public section

open scoped BigOperators

namespace QuenchedIntermittency

/-- A common ceiling on the squared slopes converts weighted squared mass to a
subquadratic moment. A zero ceiling forces every slope in the sum to vanish. -/
theorem qgood_weighted_slope_mass {ι : Type*} (s : Finset ι) (a r : ι → ℝ)
    {p H : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hH : ∀ i ∈ s, r i ^ 2 ≤ H) :
    (∑ i ∈ s, a i * r i ^ 2) * H ^ (p / 2 - 1) ≤ ∑ i ∈ s, a i * r i ^ p := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ha i hi)
  rcases (hr i hi).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, Real.zero_rpow hp.ne']
  calc
    _ ≤ r i ^ 2 * (r i ^ 2) ^ (p / 2 - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos) (hH i hi) (by linarith)) (sq_nonneg _)
    _ = r i ^ p := by
      rw [← Real.rpow_two (r i), ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
      congr 1
      ring

end QuenchedIntermittency
