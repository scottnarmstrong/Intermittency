module

public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Common.Range.Arithmetic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Summing the remainder sizes

The common remainder size in AZ 13:427 can be summed over at most
((j+1)h) resampled shells.
-/

public section

namespace AnomalousScaling.FirstOrder

/-- The factor on the right of (e.fo.reduction), summed as in AZ 13:429. -/
theorem oneShell_remainder_budget {κ : ℝ} (hκ : 2 / 3 < κ) (j : ℕ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ {γ p c : ℝ}, 0 ≤ c → c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
        ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
          ∀ L' m : ℤ, m - L' = (j + 1 : ℤ) * h →
            Real.sqrt γ * (∑ _k ∈ Finset.Ioc L' m,
              γ ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 8 * Real.sqrt ((p + h) * γ)) ≤
              (2 * ((j : ℝ) + 1)) * γ := by
  obtain ⟨γ₁, hγ₁, hγ₁256, H₁⟩ :=
    Range.exists_block_length_threshold hκ 0 (a := 1 / 2) (by norm_num) 1 one_pos
  obtain ⟨γ₂, hγ₂, _, H₂⟩ :=
    Range.exists_block_length_threshold hκ 0 (a := 1 / 4 - 1 / 128) (by norm_num) 9 one_pos
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (min_le_left _ _).trans hγ₁256, ?_⟩
  intro γ p c hc hc₁ hr h hh L' m hdiff
  obtain ⟨hγ, hγsmall, hp, hpc⟩ := hr
  dsimp only at hγ hγsmall hp hpc
  have hγ1 := hγsmall.trans (min_le_left _ _)
  have hh0 : 0 < h := (by decide : 0 < 4).trans_le
    (Range.four_le_block_length hγ (hγ1.trans hγ₁256) hκ hh)
  have hh1 : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh0
  have hrange : p ^ 2 * γ * h ≤ c ^ 2 := by
    change p ≤ c * (γ * ((blockLength κ γ : ℤ) : ℝ)) ^ (-(1 / 2 : ℝ)) at hpc
    rw [← hh, Int.cast_natCast, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 (by positivity))] at hpc
    have H := pow_le_pow_left₀ (show 0 ≤ p * Real.sqrt (γ * h) from
      mul_nonneg (by linarith only [hp]) (Real.sqrt_nonneg _)) hpc 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at H
  have hpγ := Range.mul_gamma_le_range hγ.le hh0 hc hc₁ hrange
  have hpγ' : p * γ ≤ Real.sqrt γ := by
    refine hpγ.trans ?_
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hh1 (by norm_num))
  have hsmall := (H₁ γ hγ hγ1 h hh).2
  rw [← Real.sqrt_eq_rpow, Real.rpow_one] at hsmall
  have hhγ : (h : ℝ) * γ ≤ Real.sqrt γ := by
    calc
      _ = Real.sqrt γ * (Real.sqrt γ * h) := by
        rw [← mul_assoc, Real.mul_self_sqrt hγ.le, mul_comm]
      _ ≤ Real.sqrt γ * 1 := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have hroot : Real.sqrt ((p + h) * γ) ≤ 2 * γ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_mul_natCast hγ.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, add_mul]
    linarith only [hpγ', hhγ, Real.sqrt_nonneg γ]
  have hspan : 0 ≤ m - L' := by rw [hdiff]; positivity
  have hcount : ((Finset.Ioc L' m).card : ℝ) = ((j : ℝ) + 1) * h := by
    rw [Int.card_Ioc]
    exact_mod_cast (Int.toNat_of_nonneg hspan).trans hdiff
  have hpower := (H₂ γ hγ (hγsmall.trans (min_le_right _ _)) h hh).2
  rw [Real.rpow_ofNat] at hpower
  simp only [Finset.sum_const, nsmul_eq_mul, hcount]
  calc
    _ ≤ Real.sqrt γ * (((j : ℝ) + 1) * h *
          (γ ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 8 * (2 * γ ^ (1 / 4 : ℝ)))) := by gcongr
    _ = (2 * ((j : ℝ) + 1)) * γ * (γ ^ (1 / 4 - 1 / 128 : ℝ) * (h : ℝ) ^ 9) := by
      have hγpow : Real.sqrt γ * γ ^ (1 / 2 - 1 / 128 : ℝ) * γ ^ (1 / 4 : ℝ) =
          γ * γ ^ (1 / 4 - 1 / 128 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ, ← Real.rpow_add hγ,
          show (1 / 2 + (1 / 2 - 1 / 128) + 1 / 4 : ℝ) = 1 + (1 / 4 - 1 / 128) by ring,
          Real.rpow_add hγ, Real.rpow_one]
      calc
        _ = (2 * ((j : ℝ) + 1)) * (h : ℝ) ^ 9 *
            (Real.sqrt γ * γ ^ (1 / 2 - 1 / 128 : ℝ) * γ ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [hγpow]; ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower
        (show 0 ≤ (2 * ((j : ℝ) + 1)) * γ by positivity)

end AnomalousScaling.FirstOrder
