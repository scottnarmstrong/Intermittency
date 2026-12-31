module

import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The initial scale `m₀` is `m` minus a whole number of blocks

For `m₀ = m - h ((m - a) / h)` if `a ≤ m` (and `m₀ = m` otherwise), `m = m₀ + K h` for a natural number `K`,
and `a ≤ m₀` whenever `K ≠ 0`. -/

public section

namespace IntermittentField

theorem pglaw_align (a h m : ℤ) (hh : 0 ≤ h) :
    ∃ K : ℕ, m = (if a ≤ m then m - h * ((m - a) / h) else m) + K * h ∧
      (K ≠ 0 → a ≤ if a ≤ m then m - h * ((m - a) / h) else m) := by
  by_cases ha : a ≤ m
  · simp only [ha, ↓reduceIte]
    have hq : 0 ≤ (m - a) / h := Int.ediv_nonneg (by omega) hh
    refine ⟨((m - a) / h).toNat, ?_, fun _ ↦ ?_⟩
    · rw [Int.toNat_of_nonneg hq]
      ring
    · have := Int.mul_ediv_add_emod (m - a) h
      rcases hh.eq_or_lt with h0 | h0
      · subst h0
        simp [ha]
      · have := Int.emod_nonneg (m - a) h0.ne'
        nlinarith
  · simp only [ha, ↓reduceIte]
    exact ⟨0, by simp, fun h0 ↦ absurd rfl h0⟩

end IntermittentField
