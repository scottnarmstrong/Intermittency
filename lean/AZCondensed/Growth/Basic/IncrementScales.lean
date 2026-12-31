module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum

/-!
# Grid scale and separation for increments
-/

public section

namespace AZCondensed.Growth

/-- Equation (9.15). The ceiling choice of the grid index gives the increment length bounds, the
separation bounds, and the upper bound on the grid index. -/
theorem increment_scales (m : ℤ) (r : ℝ) (hr : 0 < r)
    (hrm : r ≤ (3 : ℝ) ^ (m - 5)) :
    let n : ℤ := ⌈Real.logb 3 r⌉ + 1
    (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1) ∧
      27 ≤ (3 : ℝ) ^ (n + 2) / r ∧ (3 : ℝ) ^ (n + 2) / r < 81 ∧
      n + 2 ≤ m - 2 := by
  intro n
  have hn₂ : n - 2 = ⌈Real.logb 3 r⌉ - 1 := by dsimp [n]; omega
  have hn₁ : n - 1 = ⌈Real.logb 3 r⌉ := by dsimp [n]; omega
  have hlow : (3 : ℝ) ^ (n - 2) < r := by
    rw [← Real.rpow_intCast]
    apply (Real.lt_logb_iff_rpow_lt (by norm_num) hr).mp
    rw [hn₂]
    exact Int.lt_ceil.mp (by omega)
  have hupp : r ≤ (3 : ℝ) ^ (n - 1) := by
    rw [← Real.rpow_intCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hr).mp (hn₁.symm ▸ Int.le_ceil _)
  have h27 : (3 : ℝ) ^ (n + 2) = 27 * (3 : ℝ) ^ (n - 1) := by
    rw [show n + 2 = 3 + (n - 1) by omega, zpow_add₀ (by norm_num)]
    norm_num
  have h81 : (3 : ℝ) ^ (n + 2) = 81 * (3 : ℝ) ^ (n - 2) := by
    rw [show n + 2 = 4 + (n - 2) by omega, zpow_add₀ (by norm_num)]
    norm_num
  have hm : Real.logb 3 r ≤ ((m - 5 : ℤ) : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hr).mpr (by rwa [Real.rpow_intCast])
  refine ⟨hlow, hupp, (le_div_iff₀ hr).mpr ?_, (div_lt_iff₀ hr).mpr ?_, ?_⟩
  · rw [h27]
    exact mul_le_mul_of_nonneg_left hupp (by norm_num)
  · rw [h81]
    exact mul_lt_mul_of_pos_left hlow (by norm_num)
  · have := Int.ceil_le.mpr hm
    dsimp [n]
    omega

end AZCondensed.Growth
