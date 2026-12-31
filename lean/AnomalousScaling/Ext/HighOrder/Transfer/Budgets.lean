module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Tree.TransferRange
import AnomalousScaling.Weighted.TransferA.Lemma

/-! # Transfer budgets in the original range -/

public section

namespace AnomalousScaling.Weighted

/-- At sufficiently small amplitude, the original range pays for both the
largest moment used in transfer and the shift across a block. -/
theorem exists_transfer_budget_threshold {κ D γ₀ : ℝ} (hκ : 2 / 3 < κ) (hD : 0 < D)
    (hγ₀ : γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256)) :
    ∃ γ₁ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₁ →
        γ ≤ γ₀ ∧ ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
          D * (p * γ) ≤ 1 ∧ Real.sqrt (p * γ) * h ≤ 1 := by
  obtain ⟨γ₁, hγ₁, hγ₁', H⟩ :=
    Range.exists_block_length_threshold hκ 1 (a := 1 / 2) (by norm_num) 2
      (lt_min zero_lt_one (inv_pos.mpr hD))
  have hg : min γ₀ γ₁ ≤ 1 / 256 := (min_le_right _ _).trans hγ₁'
  refine ⟨min γ₀ γ₁, ⟨lt_min hγ₀.1 hγ₁, hg⟩, ?_⟩
  intro c γ p hc hr
  have hγ : 0 < γ := hr.1
  have hp : 1 ≤ p := hr.2.2.1
  have hps := transferRange_of_one_le (by linarith only [hκ]) hc (hg.trans_lt (by norm_num)) hr
  refine ⟨hr.2.1.trans (min_le_left _ _), ?_⟩
  intro h hh
  obtain ⟨hh₁, hsmall⟩ := H γ hγ (hr.2.1.trans (min_le_right _ _)) h hh
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hsmall
  have hsqrt : Real.sqrt γ ≤ D⁻¹ :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hh₁)).trans
      (hsmall.trans (min_le_right _ _))
  have hDγ := (mul_le_mul_of_nonneg_left hsqrt hD.le).trans_eq (mul_inv_cancel₀ hD.ne')
  exact ⟨transfer_mul_gamma_le_of_sqrt hγ.le (zero_le_one.trans hp) hps hDγ,
    transfer_sqrt_mul_height_le_one hγ.le (zero_le_one.trans hp) (Nat.cast_nonneg _)
      hps (by rw [mul_comm]; exact hsmall.trans (min_le_left _ _))⟩

end AnomalousScaling.Weighted
