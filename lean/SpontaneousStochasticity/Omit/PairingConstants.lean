module

public import SpontaneousStochasticity.Omit.PairingReadout

/-! # The common constant in the omission pairing -/

public section

namespace SpontaneousStochasticity.Omit

open scoped ENNReal

/-- The factor two from the normalized test weight and the two
signed remainder terms account for the factor four in the error
constant. -/
theorem omission_pairing_constants {x a b r₁ r₂ σ θ D γ eps CG CR Cχ C : ℝ} {ρ : ℝ≥0∞}
    (hσ : 0 ≤ σ) (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hγ : 0 ≤ γ) (heps : 0 ≤ eps)
    (hCR : 0 ≤ CR) (hCχ : 0 ≤ Cχ) (hCG : CG ≤ C) (hC : 4 * CR * Cχ ≤ C)
    (hx : x = a * b + 2 * r₁ + 2 * r₂) (ha : |a - D| ≤ CG * eps ^ 2 * γ ^ 3) (hb : |b| = σ * θ)
    (h₁ : ENNReal.ofReal |r₁| ≤ ENNReal.ofReal (σ * CR * Cχ * eps * Real.sqrt γ) * ρ)
    (h₂ : ENNReal.ofReal |r₂| ≤ ENNReal.ofReal (σ * CR * Cχ * eps * Real.sqrt γ) * ρ) :
    ENNReal.ofReal |x| ≤ ENNReal.ofReal (σ * (D + C * eps ^ 2 * γ ^ 3) * θ) +
      ENNReal.ofReal (σ * C * eps * Real.sqrt γ) * ρ := by
  let δ := eps * Real.sqrt γ
  have hδ : 0 ≤ δ := mul_nonneg heps (Real.sqrt_nonneg γ)
  let ε := 2 * CR * Cχ * δ
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hCε : ε + ε ≤ C * eps * Real.sqrt γ := by
    change 2 * CR * Cχ * δ + 2 * CR * Cχ * δ ≤ _
    rw [show 2 * CR * Cχ * δ + 2 * CR * Cχ * δ = (4 * CR * Cχ) * δ by ring, mul_assoc C]
    exact mul_le_mul_of_nonneg_right hC hδ
  have hscale {r : ℝ}
      (hr : ENNReal.ofReal |r| ≤ ENNReal.ofReal (σ * CR * Cχ * eps * Real.sqrt γ) * ρ) :
      ENNReal.ofReal |2 * r| ≤ ENNReal.ofReal (σ * ε) * ρ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul' le_rfl hr).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    dsimp only [ε, δ]
    ring
  refine (omission_pairing_readout hσ hθ hD hε hε hx
    (ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCG (sq_nonneg _)) (pow_nonneg hγ _)))
    hb (hscale h₁) (hscale h₂)).trans ?_
  refine add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hCε hσ

end SpontaneousStochasticity.Omit
