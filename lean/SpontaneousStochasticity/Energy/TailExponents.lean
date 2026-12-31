module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # The uniform scale cutoff for the exceptional-event cost -/

public section

namespace SpontaneousStochasticity.Energy

/-- The two exponents in sections/06-rate.tex:264–272 are bounded using
one block-width cutoff. The factor 256 is four times the moment order 64. -/
theorem block_exceptional_exponents {L a b : ℝ} (hL : 0 < L) (hb : 0 < b) :
    ∃ cH : ℝ, 0 < cH ∧ cH ≤ 1 ∧ L * cH ^ 2 ≤ b / 512 ∧
      ∀ {c₁ γ : ℝ}, 0 < c₁ → c₁ ≤ cH → 0 < γ →
        L * c₁ / Real.sqrt γ - a / (256 * γ) ≤ L / Real.sqrt γ - a / (256 * γ) ∧
        L * c₁ / Real.sqrt γ - b / (256 * c₁ * Real.sqrt γ) ≤
          -b / (512 * Real.sqrt γ) := by
  let cH := min 1 (Real.sqrt (b / (512 * L)))
  have hcH : 0 < cH := lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity))
  have hcH₁ : cH ≤ 1 := min_le_left _ _
  have hsq : L * cH ^ 2 ≤ b / 512 := by
    have H := pow_le_pow_left₀ hcH.le (min_le_right 1 (Real.sqrt (b / (512 * L)))) 2
    rw [Real.sq_sqrt (by positivity)] at H
    calc
      _ ≤ L * (b / (512 * L)) := mul_le_mul_of_nonneg_left H hL.le
      _ = _ := by field_simp
  refine ⟨cH, hcH, hcH₁, hsq, ?_⟩
  intro c₁ γ hc₁ hwidth hγ
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hc₁₁ := hwidth.trans hcH₁
  constructor
  · apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ hs.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc₁₁ hL.le
  · have hsmall : L * c₁ ^ 2 ≤ b / 512 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₁.le hwidth 2) hL.le).trans hsq
    have hmain : L * c₁ ≤ (b / 512) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by simpa only [pow_two, mul_assoc] using hsmall)
    have hhalf : b / 512 ≤ (b / 512) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hc₁₁
          (show 0 ≤ b / 512 by positivity))
    have hexp : L * c₁ - b / (256 * c₁) ≤ -(b / 512) := by
      have heq : b / (256 * c₁) = 2 * ((b / 512) / c₁) := by
        rw [div_mul_eq_div_div]
        ring
      rw [heq]
      linarith only [hmain, hhalf]
    simpa only [sub_div, div_div, neg_div] using div_le_div_of_nonneg_right hexp hs.le

end SpontaneousStochasticity.Energy
