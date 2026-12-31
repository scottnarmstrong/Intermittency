module

public import AZCondensed.Frozen.Defs.blockLength

/-! # `ladderScale` (Section 6)

Literal scale ladder (6.4). -/

@[expose] public section

namespace AZCondensed

noncomputable section

/-- The scale `g_b = g₀ + b h` of the ladder. -/
def ladderScale (g₀ h : ℤ) (b : ℕ) : ℤ := g₀ + (b : ℤ) * h

end

end AZCondensed
