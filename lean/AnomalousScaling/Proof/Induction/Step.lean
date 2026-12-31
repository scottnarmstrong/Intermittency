module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic estimates for the residue recurrence

The mean correction is estimated by subtracting the logarithms of the means.
-/

public section

namespace AnomalousScaling.Proof

private theorem residue_log_error {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hp : 0 < 1 + x := by linarith only [(abs_le.mp hx).1]
  have hlo := Real.one_sub_inv_le_log_of_pos hp
  have hhi := Real.log_le_sub_one_of_pos hp
  rw [abs_of_nonpos (by linarith only [hhi])]
  rw [neg_sub]
  have hdiv : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by
    field_simp
    ring
  calc
    _ ≤ x - (1 - (1 + x)⁻¹) := sub_le_sub_left hlo _
    _ = _ := hdiv
    _ ≤ x ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
      (by linarith only [(abs_le.mp hx).1])
    _ = _ := by ring

/-- Basic bounds for the logarithmic mean correction. -/
theorem residue_log_mean {C s z : ℝ} (hCs : C * s ≤ 1 / 8)
    (hz : |z| ≤ C * s) :
    |Real.log (1 + z) - z| ≤ 2 * (C * s) ^ 2 ∧
      |Real.log (1 + z)| ≤ 2 * (C * s) := by
  have hz' := residue_log_error (hz.trans (by linarith only [hCs]))
  have hsq := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at hsq
  have hquad : 2 * (C * s) ^ 2 ≤ C * s := by
    nlinarith only [mul_nonneg ((abs_nonneg z).trans hz)
      (show 0 ≤ 1 - 2 * (C * s) by linarith only [hCs])]
  have hlog : Real.log (1 + z) = (Real.log (1 + z) - z) + z := by ring
  refine ⟨hz'.trans (by linarith only [hsq]), ?_⟩
  rw [hlog]
  exact (abs_add_le ..).trans (by linarith only [hz', hsq, hquad, hz])

/-- Divide a recurrence by its exponential multiplier and take logarithms. -/
theorem residue_log_step {q z f : ℝ} (hz : 0 ≤ z) (hf : f ≤ 1 / 2)
    (hq : |q - Real.exp z| ≤ f) :
    0 < q ∧ |Real.log q - z| ≤ 2 * f ∧
      |Real.log q - z - (q - Real.exp z) / Real.exp z| ≤ 2 * f ^ 2 := by
  have he : 1 ≤ Real.exp z := Real.one_le_exp_iff.mpr hz
  have hqp : 0 < q := by linarith only [he, hf, (abs_le.mp hq).1]
  have hdiv : |(q - Real.exp z) / Real.exp z| ≤ f := by
    rw [abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
    exact hq.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hq) he)
  have heq : 1 + (q - Real.exp z) / Real.exp z = q / Real.exp z := by
    field_simp
    ring
  have ht := residue_log_error (hdiv.trans hf)
  rw [heq, Real.log_div hqp.ne' (Real.exp_ne_zero _), Real.log_exp] at ht
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  rw [sq_abs] at hsq
  have herr := ht.trans (show 2 * ((q - Real.exp z) / Real.exp z) ^ 2 ≤ 2 * f ^ 2 by
    linarith only [hsq])
  refine ⟨hqp, ?_, herr⟩
  rw [show Real.log q - z =
    (Real.log q - z - (q - Real.exp z) / Real.exp z) + (q - Real.exp z) / Real.exp z by ring]
  exact (abs_add_le ..).trans (by
    nlinarith only [herr, hdiv, mul_nonneg ((abs_nonneg _).trans hdiv)
      (show 0 ≤ 1 - 2 * f by linarith only [hf])])

end AnomalousScaling.Proof
