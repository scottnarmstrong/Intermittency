module

public import AnomalousScaling.Root.Defs.Expansion

/-! # The base-radius profile from order one -/

public section

namespace AnomalousScaling.Root

/-- At the base radius, the order-one profile bound costs at most four times
the square-root scale. The threshold is uniform in the profile constant and order. -/
theorem tProfile_rStar_le_of_one_le {κ cstar : ℝ} (hκ : 2 / 3 < κ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ cT : ℝ, 0 ≤ cT → cT ≤ 1 → ∀ Ct p : ℝ, 0 ≤ Ct → 1 ≤ p →
        tProfile Ct p γ (rStar cT cstar γ h) ≤ 4 * Ct * Real.sqrt (p * γ) := by
  obtain ⟨γ₀, hγ₀, H⟩ := tProfile_rStar_le hκ hc
  refine ⟨γ₀, hγ₀, fun γ hγ hγle h hh cT hcT hcT1 Ct p hCt hp ↦ ?_⟩
  let r := rStar cT cstar γ h
  have he := H γ hγ hγle h hh cT hcT hcT1 1 2 zero_le_one le_rfl
  change 1 * Real.sqrt (2 * γ) * Real.exp (r ^ 2 / 2) ≤ 2 * 1 * Real.sqrt (2 * γ) at he
  rw [one_mul, mul_one, mul_comm (Real.sqrt _), mul_le_mul_iff_left₀ (by positivity)] at he
  have hpow : Real.exp (r ^ 2 / p) ≤ 4 := by
    have hx : r ^ 2 / p ≤ r ^ 2 / 2 + r ^ 2 / 2 :=
      (div_le_self (sq_nonneg r) hp).trans_eq (by ring)
    refine (Real.exp_le_exp.2 hx).trans ?_
    rw [Real.exp_add]
    nlinarith only [he, Real.exp_pos (r ^ 2 / 2)]
  calc
    tProfile Ct p γ r ≤ (Ct * Real.sqrt (p * γ)) * 4 :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hCt (Real.sqrt_nonneg _))
    _ = _ := by ring

end AnomalousScaling.Root
