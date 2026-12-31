module

public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
import IntermittentField.Heights.PairScale
import IntermittentField.Heights.Profile

/-! Proof of the theorem `IntermittentField.height_pairScale_ge_min` (`sections/01-statements.tex:70-87`,
proof `sections/03-block.tex:12`). With `r_ij` the maximum in the pair scale and `c_ij` its ceiling,
`r_13 ≤ 2 max {r_12, r_23}` gives `c_13 ≤ max {c_12, c_23} + 1`, so `l_13 ≤ max {l_12, l_23} + 1`; the height
drops by at most `γ log 3` per scale. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem height_pairScale_ge_min (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (ν : ℝ) (_hν : 0 ≤ ν) (m : ℤ) (x₁ x₂ x₃ : Vec d)
    (_hx₁ : x₁ ∈ cube 0 (m - 2)) (_hx₂ : x₂ ∈ cube 0 (m - 2)) (_hx₃ : x₃ ∈ cube 0 (m - 2))
    (n₁ n₂ n₃ : ℤ) (_hn₁ : n₁ ≤ m - 2) (_hn₂ : n₂ ≤ m - 2) (_hn₃ : n₃ ≤ m - 2) :
    min (height ν γ cstar m (pairScale m x₁ x₂ n₁ n₂))
        (height ν γ cstar m (pairScale m x₂ x₃ n₂ n₃)) - γ * Real.log 3 ≤
      height ν γ cstar m (pairScale m x₁ x₃ n₁ n₃) := by
  have hγ0 := hγ.1
  have hc0 := hcstar.1
  have hlog3 : 0 ≤ γ * Real.log 3 := mul_nonneg hγ0.le (Real.log_nonneg (by norm_num))
  have hub : ∀ n n' : ℤ, ∀ x y : Vec d, pairScale m x y n n' ≤ m - 2 := fun _ _ _ _ ↦ min_le_left _ _
  have hstep := pairScale_le_max_add_one m x₁ x₂ x₃ n₁ n₂ n₃
  have h13 := hub n₁ n₃ x₁ x₃
  set a := pairScale m x₁ x₂ n₁ n₂
  set b := pairScale m x₂ x₃ n₂ n₃
  set c := pairScale m x₁ x₃ n₁ n₃
  have hmin : min (height ν γ cstar m a) (height ν γ cstar m b) ≤
      height ν γ cstar m (max a b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact min_le_right _ _
    · rw [max_eq_left h]; exact min_le_left _ _
  have hab : max a b ≤ m - 2 := max_le (hub _ _ _ _) (hub _ _ _ _)
  rcases le_or_gt c (max a b) with h | h
  · have := (height_sub_mem (ν := ν) hγ0 hc0 h hab).1
    linarith
  · have hc1 : c = max a b + 1 := by omega
    have := (height_sub_mem (ν := ν) hγ0 hc0 (l := max a b) (l' := c) h.le h13).2
    rw [hc1] at this ⊢
    have h1 : γ * (((max a b + 1 : ℤ) : ℝ) - (max a b : ℤ)) * Real.log 3 = γ * Real.log 3 := by
      push_cast; ring
    rw [h1] at this
    linarith

end IntermittentField.Provider
