module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The volume gain for the interior fluctuation scale. -/

public section

namespace AZCondensed.Slopes

/-- Proposition 8.4 (choose C1). The choice of the gap constant absorbs the exponential prefactor in
the variance bound, uniformly in the power and scale gap. -/
theorem exists_fluctuation_gap_constant (d : ℕ) (hd : 2 ≤ d) (C : ℝ) (hC : 0 < C) :
    ∃ C₁ : ℝ, max 1 (2 / (d : ℝ) * Real.logb 3 C) ≤ C₁ ∧
      ∀ (p : ℝ) (h L' j : ℤ), 2 ≤ p → 1 ≤ h →
        C₁ * (p + (h : ℝ)) ≤ ((L' - j : ℤ) : ℝ) →
        C ^ p * (3 : ℝ) ^ (-(d : ℝ) * ((L' - j : ℤ) : ℝ) / 2) ≤
          (3 : ℝ) ^ (-h) := by
  let C₁ := max 1 (2 / (d : ℝ) * Real.logb 3 C)
  refine ⟨C₁, le_rfl, ?_⟩
  intro p h L' j hp hh hgap
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hC₁ : 1 ≤ C₁ := le_max_left _ _
  have hlog : Real.logb 3 C ≤ (d : ℝ) * C₁ / 2 := by
    have hc : 2 / (d : ℝ) * Real.logb 3 C ≤ C₁ := le_max_right _ _
    have hdpos : (0 : ℝ) < d := by linarith
    have he := (mul_le_mul_of_nonneg_right hc hdpos.le)
    rw [show 2 / (d : ℝ) * Real.logb 3 C * (d : ℝ) =
      2 * Real.logb 3 C by field_simp] at he
    linarith only [he]
  have hpow : C ≤ (3 : ℝ) ^ ((d : ℝ) * C₁ / 2) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hC).mp hlog
  have hscale : (d : ℝ) * C₁ * p / 2 -
      (d : ℝ) * ((L' - j : ℤ) : ℝ) / 2 ≤ -(h : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (d : ℝ) / 2 by positivity)
    have h₂ : (h : ℝ) ≤ (d : ℝ) / 2 * C₁ * (h : ℝ) := by
      have h₃ : 1 ≤ (d : ℝ) / 2 * C₁ :=
        (le_mul_of_one_le_right (by positivity) hC₁).trans' (by linarith)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ (h : ℝ))
    linarith only [h₁, h₂]
  calc
    _ ≤ ((3 : ℝ) ^ ((d : ℝ) * C₁ / 2)) ^ p *
        (3 : ℝ) ^ (-(d : ℝ) * ((L' - j : ℤ) : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hC.le hpow (by linarith)) (by positivity)
    _ = (3 : ℝ) ^ ((d : ℝ) * C₁ * p / 2 -
        (d : ℝ) * ((L' - j : ℤ) : ℝ) / 2) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    _ ≤ _ := by
      rw [← Real.rpow_intCast, Int.cast_neg]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hscale

end AZCondensed.Slopes
