module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Elementary inequalities for the proof of Theorem 3.11 (`sections/04:105-113`)

`h = r²` with `r = √h`; `s = L p / r` is the tilt of Step 2. -/

public section

namespace LagrangianIntermittency.WingsGradient

/-- The exponent of Lemma 4.4(ii) at `s = Lp/√h`, `δ = C/h`, is at most `I (1 + C_R/√h)`,
`I = b p²/2` and `C_R = 6L + 8L² + 8C/b`. -/
theorem liwa_lower_exponent {b C L p r : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 0 ≤ p)
    (hr : 1 ≤ r) :
    b / 2 * p ^ 2 + 3 * b * p * (L * p / r) + 4 * b * (L * p / r) ^ 2 + 4 * C * p ^ 2 / r ^ 2 ≤
    b / 2 * p ^ 2 * (1 + (6 * L + 8 * L ^ 2 + 8 * C / b) / r) := by
  have hr0 : 0 < r := by linarith
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have hs0 : 0 ≤ L * p / r := by positivity
  have h1 : 4 * b * (L * p / r) ^ 2 ≤ 4 * b * L ^ 2 * p ^ 2 / r := by
    rw [div_pow, mul_div_assoc', mul_pow, div_le_div_iff₀ (by positivity) hr0]
    have : 0 ≤ 4 * b * (L ^ 2 * p ^ 2) := by positivity
    nlinarith
  have h2 : 4 * C * p ^ 2 / r ^ 2 ≤ 4 * C * p ^ 2 / r :=
    div_le_div_of_nonneg_left (by positivity) hr0 hr2
  have h3 : b / 2 * p ^ 2 * (1 + (6 * L + 8 * L ^ 2 + 8 * C / b) / r) =
      b / 2 * p ^ 2 + 3 * b * p * (L * p / r) + 4 * b * L ^ 2 * p ^ 2 / r + 4 * C * p ^ 2 / r := by
    field_simp; ring
  rw [h3]
  linarith

/-- `δ (p + 2s)² ≤ 4 C p² / h` for `δ = C/h`, `h = r²`, `s = Lp/r` with `3s ≤ p`. -/
theorem liwa_theta {C L p r : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 0 ≤ p) (hr : 1 ≤ r)
    (hs : 3 * (L * p / r) ≤ p) : C / r ^ 2 * (p + 2 * (L * p / r)) ^ 2 ≤ 4 * C * p ^ 2 / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hq : (p + 2 * (L * p / r)) ^ 2 ≤ (2 * p) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  calc C / r ^ 2 * (p + 2 * (L * p / r)) ^ 2 ≤ C / r ^ 2 * (2 * p) ^ 2 := by gcongr
    _ = 4 * C * p ^ 2 / r ^ 2 := by ring

/-- The condition of Lemma 4.4(ii) at `s = Lp/√h`, `L² = 32 C/b`, `δ = C/h`, up to the factor 4. -/
theorem liwa_condition {b C L p r : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hL2 : L ^ 2 = 32 * C / b) (hp : 0 ≤ p) (hr : 1 ≤ r) (hs : 3 * (L * p / r) ≤ p) :
    4 * (C / r ^ 2 * (p + 3 * (L * p / r)) ^ 2) ≤ b / 2 * (L * p / r) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hq : (p + 3 * (L * p / r)) ^ 2 ≤ (2 * p) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have h2 : b / 2 * (L * p / r) ^ 2 = 16 * C * p ^ 2 / r ^ 2 := by
    have : b / 2 * (L * p / r) ^ 2 = b / 2 * L ^ 2 * p ^ 2 / r ^ 2 := by field_simp
    rw [this, hL2]
    field_simp
    ring
  rw [h2]
  calc 4 * (C / r ^ 2 * (p + 3 * (L * p / r)) ^ 2) ≤ 4 * (C / r ^ 2 * (2 * p) ^ 2) := by gcongr
    _ = _ := by ring

end LagrangianIntermittency.WingsGradient
