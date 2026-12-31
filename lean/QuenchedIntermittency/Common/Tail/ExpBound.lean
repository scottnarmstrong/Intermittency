module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A Taylor bound for the exponential beyond the middle term (`04-window.tex`, Lemma 6.1 (a))

For `0 ≤ x ≤ m / 2` the terms of order `≥ m` of the series of `e^x` sum to at most twice the term of order `m`:
`e^x ≤ ∑_{k<m} x^k/k! + 2 x^m/m!`. -/

public section

open Finset

namespace QuenchedIntermittency.Common

/-- For `0 ≤ x ≤ m / 2`: `e^x ≤ ∑_{k<m} x^k/k! + 2 x^m/m!`. -/
theorem qitail_exp_le_sum_add {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (hxm : x ≤ m / 2) :
    Real.exp x ≤ ∑ k ∈ range m, x ^ k / k.factorial + 2 * (x ^ m / m.factorial) := by
  have hs : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hs' := (hasSum_nat_add_iff' m).2 hs
  have hg : HasSum (fun n : ℕ => (x ^ m / m.factorial) * (1 / 2 : ℝ) ^ n) (2 * (x ^ m / m.factorial)) := by
    have := (hasSum_geometric_two.mul_left (x ^ m / m.factorial))
    simpa [one_div, mul_comm] using this
  have hle : Real.exp x - ∑ k ∈ range m, x ^ k / k.factorial ≤ 2 * (x ^ m / m.factorial) := by
    refine hasSum_le (fun n => ?_) hs' hg
    have h1 : x ^ n ≤ (((m : ℝ) + 1) / 2) ^ n := pow_le_pow_left₀ hx (by linarith) n
    have h2 : (m.factorial : ℝ) * ((m : ℝ) + 1) ^ n ≤ (n + m).factorial := by
      rw [add_comm n m]; exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := m) (n := n)
    have hpos : (0 : ℝ) < m.factorial := by positivity
    have hpos2 : (0 : ℝ) < ((m : ℝ) + 1) ^ n := by positivity
    have h3 : x ^ m / ((n + m).factorial : ℝ) ≤ x ^ m / (m.factorial * ((m : ℝ) + 1) ^ n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    have h4 : (((m : ℝ) + 1) / 2) ^ n * (x ^ m / (m.factorial * ((m : ℝ) + 1) ^ n)) =
        x ^ m / m.factorial * (1 / 2) ^ n := by
      rw [div_pow, one_div, inv_pow]; field_simp
    calc x ^ (n + m) / ((n + m).factorial : ℝ) = x ^ n * (x ^ m / (n + m).factorial) := by
          rw [pow_add]; ring
      _ ≤ (((m : ℝ) + 1) / 2) ^ n * (x ^ m / (m.factorial * ((m : ℝ) + 1) ^ n)) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = _ := h4
  linarith

end QuenchedIntermittency.Common
