module

public import IntermittentField.Frozen.Defs.pairScale

/-! # The pair scale of three points

`sections/03-block.tex:12`: `l_13 ≤ max {l_12, l_23} + 1`, from `r_13 ≤ 2 max {r_12, r_23}` and
`2 < 3`. -/

public section

open Homogenization

namespace IntermittentField

variable {d : ℕ}

theorem pairScale_le_max_add_one (m : ℤ) (x₁ x₂ x₃ : Vec d) (n₁ n₂ n₃ : ℤ) :
    pairScale m x₁ x₃ n₁ n₃ ≤ max (pairScale m x₁ x₂ n₁ n₂) (pairScale m x₂ x₃ n₂ n₃) + 1 := by
  set r₁₂ := max (max ((3 : ℝ) ^ n₁) ((3 : ℝ) ^ n₂)) ‖x₁ - x₂‖ with hr₁₂
  set r₂₃ := max (max ((3 : ℝ) ^ n₂) ((3 : ℝ) ^ n₃)) ‖x₂ - x₃‖ with hr₂₃
  set r₁₃ := max (max ((3 : ℝ) ^ n₁) ((3 : ℝ) ^ n₃)) ‖x₁ - x₃‖ with hr₁₃
  have p₁ : (0 : ℝ) < (3 : ℝ) ^ n₁ := by positivity
  have p₂ : (0 : ℝ) < (3 : ℝ) ^ n₂ := by positivity
  have h12 : (3 : ℝ) ^ n₁ ≤ r₁₂ := (le_max_left _ _).trans (le_max_left _ _)
  have h12' : ‖x₁ - x₂‖ ≤ r₁₂ := le_max_right _ _
  have h23 : (3 : ℝ) ^ n₃ ≤ r₂₃ := (le_max_right _ _).trans (le_max_left _ _)
  have h23' : ‖x₂ - x₃‖ ≤ r₂₃ := le_max_right _ _
  have hp₁₂ : 0 < r₁₂ := lt_of_lt_of_le p₁ h12
  have hp₂₃ : 0 < r₂₃ := lt_of_lt_of_le (by positivity) h23
  have hR : r₁₃ ≤ 2 * max r₁₂ r₂₃ := by
    have h1 : ‖x₁ - x₃‖ ≤ ‖x₁ - x₂‖ + ‖x₂ - x₃‖ := by
      simpa using norm_add_le (x₁ - x₂) (x₂ - x₃)
    refine max_le (max_le ?_ ?_) ?_ <;>
      linarith [le_max_left r₁₂ r₂₃, le_max_right r₁₂ r₂₃]
  have hceil : ⌈Real.logb 3 r₁₃⌉ ≤
      max ⌈Real.logb 3 r₁₂⌉ ⌈Real.logb 3 r₂₃⌉ + 1 := by
    rw [Int.ceil_le]
    have hl2 : Real.logb 3 2 ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    have hpos : 0 < max r₁₂ r₂₃ := lt_max_of_lt_left hp₁₂
    have hr13 : 0 < r₁₃ := lt_of_lt_of_le p₁ ((le_max_left _ _).trans (le_max_left _ _))
    calc Real.logb 3 r₁₃ ≤ Real.logb 3 (2 * max r₁₂ r₂₃) :=
          Real.logb_le_logb_of_le (by norm_num) hr13 hR
      _ = Real.logb 3 2 + Real.logb 3 (max r₁₂ r₂₃) := Real.logb_mul (by norm_num) hpos.ne'
      _ ≤ _ := by
        push_cast
        have hm : Real.logb 3 (max r₁₂ r₂₃) ≤ ((max ⌈Real.logb 3 r₁₂⌉ ⌈Real.logb 3 r₂₃⌉ : ℤ) : ℝ) := by
          rcases le_total r₁₂ r₂₃ with h | h
          · rw [max_eq_right h]
            exact (Int.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
          · rw [max_eq_left h]
            exact (Int.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
        push_cast at hm
        linarith
  unfold pairScale
  rw [← hr₁₂, ← hr₂₃, ← hr₁₃]
  omega

end IntermittentField
