module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Common.Range.Arithmetic

/-!
# The condition on the block length in the tree of windows

AZ `sections/08-weighted.tex:123`: in the range `h` is large, so that `3^h ≥ ρ_c + 3`, the
condition on `h` of Lemmas `l.wt.sigma`, `l.wt.shells` and `l.wt.robust`.
-/

public section

open AnomalousScaling.Root

namespace AnomalousScaling.Weighted

/-- `3^h ≥ ρ_c + 3` for the block length `h` of every small `γ` (AZ 08:123). -/
theorem exists_rhoC_add_three_le_three_pow (d : ℕ) {κ : ℝ} (hκ : 2 / 3 < κ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → rhoC d + 3 ≤ (3 : ℝ) ^ h := by
  obtain ⟨γ₀, hγ₀, hγ₀', H⟩ :=
    Range.exists_block_length_threshold hκ (rhoC d + 3) one_pos 0 one_pos
  exact ⟨γ₀, hγ₀, hγ₀', fun γ hγ hle h hh ↦ (H γ hγ hle h hh).1.trans
    (by exact_mod_cast (Nat.lt_pow_self (n := h) (by norm_num : 1 < 3)).le)⟩

end AnomalousScaling.Weighted
