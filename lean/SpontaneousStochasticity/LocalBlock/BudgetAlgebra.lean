module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith

/-! # Scalar algebra for the exceptional tails and final error budget -/

public section

namespace SpontaneousStochasticity.LocalBlock

open scoped ENNReal

/-- Taking the probability power rescales the exponent of the tail. -/
theorem localBlock_lowerTail_power (γ p A c r : ℝ)
    (hA : 0 ≤ A) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h : p ≤ A * Real.exp (-c / Real.sqrt γ)) :
    p ^ r ≤ A ^ r * Real.exp (-(c * r) / Real.sqrt γ) := by
  refine (Real.rpow_le_rpow hp h hr).trans_eq ?_
  rw [Real.mul_rpow hA (Real.exp_nonneg _), Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 2
  ring

/-- The sensitivities and the four lower-shell estimates combine with the upper tail. -/
theorem localBlock_finishBudget (sens ρ c₂ cmain errHi errOut errBad errMain errGood : ℝ)
    (hs : 0 ≤ sens) (hρ : 0 ≤ ρ) (hc₂ : 0 ≤ c₂) (hcm : 0 ≤ cmain)
    (hHi : 0 ≤ errHi) (hOut : 0 ≤ errOut) (hBad : 0 ≤ errBad)
    (hMain : 0 ≤ errMain) (hGood : 0 ≤ errGood)
    (hsen : cmain ≤ c₂) (herr : errHi + errOut + errBad + errMain + errGood ≤ 1 / 4) :
    ENNReal.ofReal errHi * ENNReal.ofReal ρ +
      ENNReal.ofReal errOut * ENNReal.ofReal ρ +
      ENNReal.ofReal errBad * ENNReal.ofReal ρ +
      (ENNReal.ofReal (cmain * sens) + ENNReal.ofReal errMain * ENNReal.ofReal ρ) +
      ENNReal.ofReal errGood * ENNReal.ofReal ρ ≤
    ENNReal.ofReal (c₂ * sens) + (1 / 4 : ℝ≥0∞) * ENNReal.ofReal ρ := by
  have hq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hq]
  simp only [← ENNReal.ofReal_mul hHi, ← ENNReal.ofReal_mul hOut, ← ENNReal.ofReal_mul hBad,
    ← ENNReal.ofReal_mul hMain, ← ENNReal.ofReal_mul hGood,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [mul_le_mul_of_nonneg_right hsen hs, mul_le_mul_of_nonneg_right herr hρ])

end SpontaneousStochasticity.LocalBlock
