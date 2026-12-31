module

public import AnomalousScaling.Frozen.Defs.admissibleRange

/-! The range from order one in *The multifractal structure*, Section 6.1. -/

public section

namespace AnomalousScaling

/-- *The multifractal structure*'s range `𝓡₁(c, γ₀)`. The upper endpoint uses the same block length
as AZ. -/
@[expose] def pressureRange (κ c γ₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 ≤ γ₀ ∧ 1 ≤ q.2 ∧ q.2 ≤ c * (q.1 * blockLength κ q.1) ^ (-(1 / 2 : ℝ))}

/-- The order-two range is contained in the pressure range at the same thresholds. -/
theorem admissibleRange_subset_pressureRange (κ c γ₀ : ℝ) :
    admissibleRange κ c γ₀ ⊆ pressureRange κ c γ₀ :=
  fun _ h ↦ ⟨h.1, h.2.1, one_le_two.trans h.2.2.1, h.2.2.2⟩

end AnomalousScaling
