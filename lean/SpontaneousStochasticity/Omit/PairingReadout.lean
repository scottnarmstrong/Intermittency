module

public import SpontaneousStochasticity.Interfaces.Omit

/-! # The absolute-value readout of the expanded pairing -/

public section

namespace SpontaneousStochasticity.Omit

open scoped ENNReal

/-- The factorized main term and the two signed errors give the exact
scalar form of sections/05-contraction.tex:181–182. -/
theorem omission_pairing_readout {x a b r₁ r₂ s θ D δ ε₁ ε₂ : ℝ} {ρ : ℝ≥0∞}
    (hs : 0 ≤ s) (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hx : x = a * b + r₁ + r₂) (ha : |a - D| ≤ δ) (hb : |b| = s * θ)
    (h₁ : ENNReal.ofReal |r₁| ≤ ENNReal.ofReal (s * ε₁) * ρ)
    (h₂ : ENNReal.ofReal |r₂| ≤ ENNReal.ofReal (s * ε₂) * ρ) :
    ENNReal.ofReal |x| ≤ ENNReal.ofReal (s * (D + δ) * θ) + ENNReal.ofReal (s * (ε₁ + ε₂)) * ρ := by
  have ha' : |a| ≤ D + δ := by
    calc
      _ = |(a - D) + D| := by rw [sub_add_cancel]
      _ ≤ |a - D| + |D| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hD]; linarith only [ha]
  have hM : |a * b| ≤ s * (D + δ) * θ := by
    rw [abs_mul, hb]
    exact (mul_le_mul_of_nonneg_right ha' (mul_nonneg hs hθ)).trans_eq (by ring)
  have he : |x| ≤ |a * b| + |r₁| + |r₂| := by
    rw [hx]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have H := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at H
  refine H.trans ((add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hM) h₁) h₂).trans_eq ?_)
  rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (mul_nonneg hs hε₁) (mul_nonneg hs hε₂), ← mul_add]

end SpontaneousStochasticity.Omit
