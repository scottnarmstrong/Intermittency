module

public import AnomalousScaling.Frozen.Defs.blockLength

/-! # The admissible range with a variable lower order -/

public section

namespace AnomalousScaling.Second

/-- The range `𝓡_a(c, γ₀)`: pairs `(γ, p)` with `0 < γ ≤ γ₀` and `a ≤ p ≤ c (γh)^{-1/2}`. -/
@[expose] def orderRange (a κ c γ₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 ≤ γ₀ ∧ a ≤ q.2 ∧ q.2 ≤ c * (q.1 * blockLength κ q.1) ^ (-(1 / 2 : ℝ))}

end AnomalousScaling.Second
