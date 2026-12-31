module

public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Ext.Roots.Profile

/-! # Comparison of moment orders for the canonical error transfer -/

public section

namespace AnomalousScaling.Weighted

/-- At sufficiently small amplitude, raising the order to at least two stays
within the upper range used to estimate the transfer coefficients. -/
theorem exists_transfer_order_threshold {κ cstar : ℝ} (hκ : 2 / 3 < κ) (hcstar : 0 < cstar) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ {γ₀ γ p c : ℝ}, 0 < γ → γ ≤ γ₀ → γ ≤ γ₁ → 1 ≤ p → c ≤ 1 →
        p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        (γ, max p 2) ∈ admissibleRange κ 1 γ₀ := by
  obtain ⟨γ₁, hγ₁, H⟩ := Root.exists_orderOne_threshold hκ hcstar one_pos
  refine ⟨γ₁, hγ₁, ?_⟩
  intro γ₀ γ p c hγ hγ₀ hγ₁ hp hc hpc
  have hh : 0 ≤ (blockLength κ γ : ℝ) :=
    Int.cast_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _)))
  have hb := Real.rpow_nonneg (mul_nonneg hγ.le hh) (-(1 / 2 : ℝ))
  exact ⟨hγ, hγ₀, le_max_right _ _, max_le
    (hpc.trans (mul_le_mul_of_nonneg_right hc hb)) (by simpa only [one_mul] using (H γ p hγ hγ₁ hp).1)⟩

/-- The factor from summing over a block is at most one at the transfer scale. -/
theorem transfer_sqrt_mul_height_le_one {γ p H : ℝ} (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hps : p * Real.sqrt γ ≤ 1) (hs : H ^ 2 * Real.sqrt γ ≤ 1) :
    Real.sqrt (p * γ) * H ≤ 1 := by
  apply (sq_le_one_iff₀ (mul_nonneg (Real.sqrt_nonneg _) hH)).1
  calc
    (Real.sqrt (p * γ) * H) ^ 2 = (p * Real.sqrt γ) * (H ^ 2 * Real.sqrt γ) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hp hγ)]
      linear_combination -(p * H ^ 2) * Real.mul_self_sqrt hγ
    _ ≤ 1 := (mul_le_mul hps hs (by positivity) zero_le_one).trans_eq (one_mul _)

end AnomalousScaling.Weighted
