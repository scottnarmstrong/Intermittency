module

public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Exponents.Conventions.Real

/-!
# Joining: the combined constants `γB`, `crg` (08:199–200, e.B.joining)

The constants of `exjoin_short`, `exmax_cond`, `exconv_short` (each `(γ, p)` with `γ ≤ γ₀` and
`p ≤ c (γ h)^{-1/2}`) are combined into a single pair: take `c`, `γ₀` the minima of those of the three results; then
`exjchain_const` gives `crg ≤ c` and `γB ≤ γ₀` with `4 ≤ crg (γ h)^{-1/2}` for `γ ≤ γB`, as asserted in
(e.B.joining) (via `exconv_blockLength_threshold` at `c = crg²/16`).
-/

public section

open AnomalousScaling

namespace IntermittentField

theorem exjchain_const {κ : ℝ} (hκ : 2 / 3 < κ) {c γ₀ : ℝ} (hc : 0 < c) (hγ₀ : 0 < γ₀) :
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ crg ≤ c ∧ γB ≤ γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      0 < γ * blockLength κ γ ∧ 4 ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨γ', hγ', -, H⟩ := exconv_blockLength_threshold hκ 1 (c := c ^ 2 / 16) (by positivity)
  refine ⟨min γ' γ₀, c, lt_min hγ' hγ₀, hc, le_rfl, min_le_right _ _, fun γ hγ hle ↦ ?_⟩
  obtain ⟨h1, h2⟩ := H γ hγ (hle.trans (min_le_left _ _))
  have hpos : 0 < γ * blockLength κ γ := mul_pos hγ (by linarith)
  refine ⟨hpos, ?_⟩
  have hs : Real.sqrt (γ * blockLength κ γ) ≤ c / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [h2]
  have hs0 : 0 < Real.sqrt (γ * blockLength κ γ) := Real.sqrt_pos.2 hpos
  rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  rw [← div_eq_mul_inv, le_div_iff₀ hs0]
  nlinarith only [hs]

end IntermittentField
