module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # The aligned scale in the conclusion of Theorem 3.1

The lower cutoff of the residue comparison is the last scale congruent to
`m` modulo `h` at or below `l + 2` (`05-lower.tex:42`).
-/

public section

namespace QuenchedIntermittency

/-- The ceiling formula aligns the comparison scale, keeps it within one
block of the window, and leaves room above the observation scale `n`. -/
theorem qilowC_residue_start {m l n h kin : ℤ} (hh : 0 < h)
    (hml : l + 2 ≤ m) (hln : n + kin ≤ l) (hkin : h < kin) :
    let m₁ := m - ⌈((m - l - 2 : ℤ) : ℝ) / (h : ℝ)⌉ * h
    h ∣ m - m₁ ∧ 0 ≤ l + 2 - m₁ ∧ l + 2 - m₁ < h ∧ m - m₁ ≤ m - l + h ∧
      n + 2 < m₁ ∧ m₁ ≤ m := by
  intro m₁
  let a := ((m - l - 2 : ℤ) : ℝ) / (h : ℝ)
  let c := ⌈a⌉
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hlo : (m - l - 2 : ℤ) ≤ c * h := by
    exact_mod_cast (div_le_iff₀ hhR).1 (Int.le_ceil a)
  have hc : (c : ℝ) - 1 < a := by linarith only [Int.ceil_lt_add_one a]
  have hhi : c * h < m - l - 2 + h := by
    have H := (lt_div_iff₀ hhR).1 hc
    rw [sub_mul, one_mul] at H
    exact_mod_cast (by linarith only [H] : (c : ℝ) * h < ((m - l - 2 : ℤ) : ℝ) + h)
  have hm₁ : m₁ = m - c * h := rfl
  refine ⟨⟨c, by rw [hm₁, sub_sub_cancel, mul_comm]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end QuenchedIntermittency
