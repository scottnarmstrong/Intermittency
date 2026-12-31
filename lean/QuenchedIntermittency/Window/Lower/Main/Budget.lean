module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The discarded-cell probability budget -/

public section

namespace QuenchedIntermittency.Window

/-- The probability loss from discarding local bad events is uniformly small
once the block length is large, even with the (p)-dependent second moment. -/
theorem qiwinlowB_discard_budget {D K c η : ℝ} (hD : 1 ≤ D) (hK : 0 < K) (hc : 0 < c)
    (hη : 0 < η) :
    ∃ H : ℝ, ∀ h p : ℝ, H ≤ h → 2 ≤ p →
      4 * D ^ (p / 2) * Real.sqrt (K * Real.exp (-(c * h * p))) ≤ η := by
  let L := max 0 (Real.log (4 * Real.sqrt K / η))
  refine ⟨max (2 * Real.log D / c) (2 * L / c), fun h p hh hp ↦ ?_⟩
  have hhD := (div_le_iff₀ hc).1 ((le_max_left _ _).trans hh)
  have hhL := (div_le_iff₀ hc).1 ((le_max_right _ _).trans hh)
  have hL : 0 ≤ L := le_max_left _ _
  have hx : Real.log D * (p / 2) + -(c * h * p) / 2 ≤ -L := by
    have H₁ := mul_le_mul_of_nonneg_right (show Real.log D ≤ c * h / 2 by linarith only [hhD]) (show 0 ≤ p by linarith)
    have H₂ := mul_le_mul_of_nonneg_left hp hL
    have H₃ := mul_le_mul_of_nonneg_right (show L ≤ c * h / 2 by linarith only [hhL]) (show 0 ≤ p by linarith)
    linarith only [H₁, H₂, H₃]
  have hcut : (4 * Real.sqrt K / η) ≤ Real.exp L := by
    rw [← Real.exp_log (show 0 < 4 * Real.sqrt K / η by positivity)]
    exact Real.exp_le_exp.2 (le_max_right _ _)
  have hcut' : 4 * Real.sqrt K * Real.exp (-L) ≤ η := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    simpa only [mul_comm η] using (div_le_iff₀ hη).1 hcut
  rw [Real.sqrt_mul hK.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
    Real.rpow_def_of_pos (zero_lt_one.trans_le hD)]
  calc
    _ = 4 * Real.sqrt K * Real.exp (Real.log D * (p / 2) + -(c * h * p) / 2) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx) (by positivity)).trans hcut'

end QuenchedIntermittency.Window
