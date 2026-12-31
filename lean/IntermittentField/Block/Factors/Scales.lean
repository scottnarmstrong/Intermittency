module

public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Common.Range.Arithmetic

/-! # Scale bookkeeping for the block factors

For `γ` small the block length is positive and `γ h` is below any prescribed bound; the block scales
`L' ≤ L ≤ m` are ordered once `h ≥ 0`.
-/

public section

open AnomalousScaling

namespace IntermittentField

/-- For small `γ`: `C ≤ h` and `γ ^ a h ^ p ≤ c`, for the block length `h = ⌈κ |log₃ γ|⌉`. -/
theorem bkfac_threshold_rpow {κ : ℝ} (hκ : 2 / 3 < κ) (C : ℝ) {a : ℝ} (ha : 0 < a) (p : ℝ) {c : ℝ}
    (hc : 0 < c) : ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      C ≤ (blockLength κ γ : ℝ) ∧ γ ^ a * (blockLength κ γ : ℝ) ^ p ≤ c := by
  obtain ⟨γ₀, h0, h1, H⟩ := Range.exists_block_length_threshold hκ C ha p hc
  refine ⟨γ₀, h0, h1, fun γ hγ hle ↦ ?_⟩
  have hnn : 0 ≤ blockLength κ γ := Int.ceil_nonneg
    (mul_nonneg (by linarith only [hκ]) (abs_nonneg _))
  have hh : (((blockLength κ γ).toNat : ℕ) : ℤ) = ⌈κ * |Real.logb 3 γ|⌉ := Int.toNat_of_nonneg hnn
  have hcast : (((blockLength κ γ).toNat : ℕ) : ℝ) = (blockLength κ γ : ℝ) := by
    exact_mod_cast hh
  rw [← hcast]
  exact H γ hγ hle _ hh

/-- For small `γ` the block length is positive and `γ h ≤ c` (03:73, the choice of `γ₀`). -/
theorem bkfac_threshold {κ : ℝ} (hκ : 2 / 3 < κ) {c : ℝ} (hc : 0 < c) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      0 < blockLength κ γ ∧ γ * blockLength κ γ ≤ c := by
  obtain ⟨γ₀, h0, h1, H⟩ := bkfac_threshold_rpow hκ 1 one_pos 1 hc
  simp only [Real.rpow_one] at H
  exact ⟨γ₀, h0, h1, fun γ hγ hle ↦
    ⟨by exact_mod_cast one_pos.trans_le (H γ hγ hle).1, (H γ hγ hle).2⟩⟩

/-- The window of Theorem 3.14: `2 ≤ c (γ h)^{-1/2}` for small `γ`. -/
theorem bkfac_window {κ : ℝ} (hκ : 2 / 3 < κ) {c : ℝ} (hc : 0 < c) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      2 ≤ c * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨γ₀, h0, -, H⟩ := bkfac_threshold hκ (c := c ^ 2 / 4) (by positivity)
  refine ⟨γ₀, h0, fun γ hγ hle ↦ ?_⟩
  obtain ⟨hh, hsmall⟩ := H γ hγ hle
  have hx : 0 < γ * (blockLength κ γ : ℝ) := mul_pos hγ (by exact_mod_cast hh)
  have hsq : Real.sqrt (γ * (blockLength κ γ : ℝ)) ≤ c / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hx)]
  linarith

/-- The block scales are ordered: `n + 2 ≤ m − h − j₀ h ≤ m − h ≤ m` (as `j₀ + 1 ≤ j₁`). -/
theorem bkfac_scale_le {h n m : ℤ} {j₀ j₁ : ℕ} (hh : 0 ≤ h) (hj : j₀ + 1 ≤ j₁)
    (hm : n + 2 + j₁ * h ≤ m) :
    n + 2 ≤ m - h - j₀ * h ∧ m - h - j₀ * h ≤ m - h ∧ m - h ≤ m := by
  have h1 : ((j₀ : ℤ) + 1) * h ≤ j₁ * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh
  have h2 : 0 ≤ (j₀ : ℤ) * h := mul_nonneg (by positivity) hh
  refine ⟨by linarith, by linarith, by linarith⟩

end IntermittentField
