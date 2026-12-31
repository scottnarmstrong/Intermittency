module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Absorption of the two order-64 moment inequalities -/

public section

namespace SpontaneousStochasticity.Energy

/-- Substitution of the upper inequality into the lower inequality at the
tolerance chosen in sections/06-rate.tex:260–263. The two error coefficients
may be different before substitution. -/
theorem block_moment_absorption {η₀ C₁ C₂ : ℝ} (hη₀ : 0 < η₀)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    let η := min η₀ (2 * C₂ * (1 + C₁))⁻¹
    0 < η ∧ ∀ {D G E Cupper Clower : ℝ}, 0 ≤ D →
      G ≤ C₁ * (1 + η * D) + Cupper * E →
      D ≤ C₂ * (G + η * D) + Clower * E →
      D ≤ 2 * C₁ * C₂ + 2 * (C₂ * Cupper + Clower) * E := by
  let a := 2 * C₂ * (1 + C₁)
  have ha : 0 < a := mul_pos (mul_pos (by norm_num) hC₂) (by linarith only [hC₁])
  let η := min η₀ a⁻¹
  change 0 < η ∧ _
  refine ⟨lt_min hη₀ (inv_pos.mpr ha), ?_⟩
  intro D G E Cupper Clower hD hupper hlower
  have hη : η * a ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right η₀ a⁻¹) ha.le).trans_eq
    (inv_mul_cancel₀ ha.ne')
  have hsmall : C₂ * (1 + C₁) * (η * D) ≤ D / 2 := by
    have := mul_le_mul_of_nonneg_right hη hD
    dsimp only [a] at this
    nlinarith only [this]
  change G ≤ C₁ * (1 + η * D) + Cupper * E at hupper
  change D ≤ C₂ * (G + η * D) + Clower * E at hlower
  have hsub := mul_le_mul_of_nonneg_left hupper hC₂.le
  nlinarith only [hlower, hsub, hsmall]

end SpontaneousStochasticity.Energy
