module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Conversion of the clipping tail to a relative variance error -/

public section

namespace SpontaneousStochasticity.Gain

/-- A relative square-root error of one fiftieth implies the required
one-twentieth error for the variances. -/
theorem comparison_variance_error_of_sqrt_error {μ μtr : ℝ} (hμ : 0 ≤ μ) (htr : 0 ≤ μtr)
    (h : |Real.sqrt μtr - Real.sqrt μ| ≤ Real.sqrt μ / 50) :
    |μtr - μ| ≤ μ / 20 := by
  have ha := Real.sqrt_nonneg μ
  have hb := Real.sqrt_nonneg μtr
  have hc : Real.sqrt μtr + Real.sqrt μ ≤ (101 / 50) * Real.sqrt μ := by
    linarith only [(abs_le.mp h).2]
  calc
    |μtr - μ| = |Real.sqrt μtr - Real.sqrt μ| * (Real.sqrt μtr + Real.sqrt μ) := by
      rw [← abs_of_nonneg (add_nonneg hb ha), ← abs_mul]
      congr 1
      rw [sub_mul, mul_add, mul_add]
      nlinarith only [Real.sq_sqrt hμ, Real.sq_sqrt htr]
    _ ≤ (Real.sqrt μ / 50) * ((101 / 50) * Real.sqrt μ) :=
      mul_le_mul h hc (add_nonneg hb ha) (by positivity)
    _ ≤ μ / 20 := by nlinarith only [Real.sq_sqrt hμ, hμ]

/-- At fixed positive constants, the exponential clipping error is at most
a fiftieth of the square root of the active lower variance scale. -/
theorem comparison_relative_truncation_threshold {a k C : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hC : 0 < C) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 32 ∧ ∀ gamma : ℝ, 0 < gamma → gamma ≤ delta →
      ∀ μ : ℝ, k * Real.sqrt gamma ≤ μ →
        C * Real.exp (-a / Real.sqrt gamma) ≤ Real.sqrt μ / 50 := by
  let K := C / a
  have hK : 0 < K := div_pos hC ha
  let x := k / (50 * K) ^ 2
  have hx : 0 < x := div_pos hk (sq_pos_of_pos (by positivity))
  refine ⟨min (1 / 32) (x ^ 2), lt_min (by norm_num) (sq_pos_of_pos hx), min_le_left _ _, ?_⟩
  intro gamma hg hγ μ hμ
  have hg' := Real.sqrt_pos.2 hg
  have hX : Real.sqrt gamma ≤ x := by
    simpa only [Real.sqrt_sq hx.le] using Real.sqrt_le_sqrt (hγ.trans (min_le_right _ _))
  have hs : (50 * K * Real.sqrt gamma) ^ 2 ≤ μ := by
    have hh := (le_div_iff₀ (sq_pos_of_pos (mul_pos (by norm_num) hK))).mp hX
    calc
      _ = Real.sqrt gamma * ((Real.sqrt gamma) * (50 * K) ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh hg'.le).trans (by simpa only [mul_comm] using hμ)
  have he : Real.exp (-a / Real.sqrt gamma) ≤ Real.sqrt gamma / a := by
    have hz : 0 < a / Real.sqrt gamma := div_pos ha hg'
    rw [neg_div, Real.exp_neg]
    simpa only [inv_div] using
      inv_anti₀ hz (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  calc
    _ ≤ C * (Real.sqrt gamma / a) := mul_le_mul_of_nonneg_left he hC.le
    _ = K * Real.sqrt gamma := by dsimp only [K]; ring
    _ ≤ _ := by
      have hh := Real.sqrt_le_sqrt hs
      rw [Real.sqrt_sq (by positivity)] at hh
      linarith only [hh]

end SpontaneousStochasticity.Gain
