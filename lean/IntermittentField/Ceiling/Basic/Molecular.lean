module

public import AnomalousScaling.Frozen.Defs.molecularRatio

/-! # The molecular ratio as a function of the scale

`ϱ_l = ν² γ / (c* 3^{2γ l})` (AZ's `molecularRatio`) is nonnegative, and `ϱ_l = 3^{4γ} ϱ_{l+2}`:
it decreases with the scale, with a factor `3^{4γ} → 1` per two scales. Used by Remark 3.14
(`sections/01-statements.tex:403-405`). -/

public section

open AnomalousScaling

namespace IntermittentField

theorem molecularRatio_nonneg (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) (l : ℤ) :
    0 ≤ molecularRatio ν γ cstar l := by
  unfold molecularRatio
  positivity

theorem molecularRatio_eq_mul_add_two (ν : ℝ) {γ cstar : ℝ} (hc : 0 < cstar) (l : ℤ) :
    molecularRatio ν γ cstar l = (3 : ℝ) ^ (4 * γ) * molecularRatio ν γ cstar (l + 2) := by
  unfold molecularRatio
  have h : (3 : ℝ) ^ (2 * γ * ((l + 2 : ℤ) : ℝ)) = (3 : ℝ) ^ (2 * γ * (l : ℝ)) * (3 : ℝ) ^ (4 * γ) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  rw [h]
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (2 * γ * (l : ℝ)) := by positivity
  have h2 : (0 : ℝ) < (3 : ℝ) ^ (4 * γ) := by positivity
  field_simp

theorem molecularRatio_add_two_le (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) (l : ℤ) :
    molecularRatio ν γ cstar (l + 2) ≤ molecularRatio ν γ cstar l := by
  rw [molecularRatio_eq_mul_add_two ν hc l]
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (4 * γ) := Real.one_le_rpow (by norm_num) (by positivity)
  nlinarith [molecularRatio_nonneg ν hγ hc (l + 2)]

end IntermittentField
