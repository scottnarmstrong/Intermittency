module

public import AZCondensed.Frozen.Defs.ladderScale

/-! # `maximalHistory` (Section 6)

Literal history predicate (6.5); `S` is the observation moment as a function of scale. -/

@[expose] public section

open scoped ENNReal

namespace AZCondensed

noncomputable section

/-- The history condition through `k` for the ladder with base `g₀` and step `h`. -/
def maximalHistory (S : ℤ → ℝ≥0∞) (n g₀ h : ℤ) (k : ℕ) : Prop :=
  1 / 2 ≤ S (n + 2) ∧
  ∀ a b : ℕ, a ≤ b → b ≤ k →
    max (S (n + 2)) (S (ladderScale g₀ h a)) ≤ 2 * S (ladderScale g₀ h b) ∧
      2 * S (ladderScale g₀ h b) < ⊤

end

end AZCondensed
