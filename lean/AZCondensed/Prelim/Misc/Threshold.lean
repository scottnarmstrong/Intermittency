module

public import Mathlib.Data.ENat.SuccOrder

/-! # The discrete minimal-scale threshold -/

public section

namespace AZCondensed.Misc

/-- Proposition 5.1 (threshold integer). The threshold of ABK Proposition 4.8 has codomain `ℕ∞`, so
the strict tail above `K - i - 1` is the non-strict tail at `K - i`. -/
theorem threshold_tail_eq {Ω : Type*} (Z : Ω → ℕ∞) (K i : ℤ) (hi : i ≤ K - 2) :
    {ω | (((K - i - 1).toNat : ℕ) : ℕ∞) < Z ω} =
      {ω | (((K - i).toNat : ℕ) : ℕ∞) ≤ Z ω} := by
  have h : (K - i).toNat = (K - i - 1).toNat + 1 := by omega
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h, Nat.cast_add, Nat.cast_one,
    ENat.natCast_add_one_le_iff]

end AZCondensed.Misc
