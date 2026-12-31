module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The scale `(γ h)^{-1/2}` (`06-zero.tex:18`)

`p_♭ = c_♭ (γ h)^{-1/2}` with `c_♭ > 0`: if this is positive then `γ h > 0`, since a real power `y^{-1/2}` with `y ≤ 0`
vanishes in Mathlib (`cos (π/2) = 0` for `y < 0`, `0^s = 0` for `s ≠ 0`).
-/

public section

namespace QuenchedIntermittency.Zero

theorem qizero_pos_of_rpow_neg_half_pos {y : ℝ} (h : 0 < y ^ (-(1 / 2 : ℝ))) : 0 < y := by
  by_contra hy
  rcases (not_lt.1 hy).lt_or_eq with hlt | rfl
  · rw [Real.rpow_def_of_neg hlt] at h
    have : Real.cos (-(1 / 2 : ℝ) * Real.pi) = 0 := by
      rw [show -(1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    rw [this, mul_zero] at h
    exact lt_irrefl _ h
  · rw [Real.zero_rpow (by norm_num)] at h
    exact lt_irrefl _ h

end QuenchedIntermittency.Zero
