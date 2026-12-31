module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IntermittentField.Exponents.Second.Two

/-!
# (e.B.dissipation) from (e.ex.two): logarithms (08:266)

A two-sided bound `c (N+3)^{-12q} 3^{-γqN} S ≤ D ≤ C (N+3)^{24q} 3^{-γqN} S` gives
`|log D - log S + γ q N log 3| ≤ (|log c| + |log C| + 48 q) log (N+2)` for `N ≥ 2`
(`exdiss_log_bound`), and consequently `log₃ D / N` has the limit of `log₃ S / N` minus `γ q`
(`exdiss_tendsto`).
-/

public section

open Filter Topology
open scoped ENNReal

namespace IntermittentField

theorem exdiss_log_bound (c C q γ : ℝ) (hc : 0 < c) (hC : 0 < C) (hq : 0 < q) (N : ℤ) (hN : 2 ≤ N)
    (D S : ℝ≥0∞) (hD0 : 0 < D) (hDt : D < ⊤)
    (hl : ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-12 * q) * (3 : ℝ) ^ (-(γ * q * N))) * S ≤ D)
    (hu : D ≤ ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) * S) :
    |Real.log D.toReal - Real.log S.toReal + γ * q * N * Real.log 3| ≤
      (|Real.log c| + |Real.log C| + 48 * q) * Real.log ((N : ℝ) + 2) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx3 : (0 : ℝ) < (N : ℝ) + 3 := by linarith
  have hlp : 0 < ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-12 * q) * (3 : ℝ) ^ (-(γ * q * N))) :=
    ENNReal.ofReal_pos.2 (by positivity)
  have hS0 : S ≠ 0 := by
    rintro rfl
    simp at hu
    exact hD0.ne' hu
  have hSt : S ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.mul_top hlp.ne'] at hl
    exact absurd hDt (not_lt.2 hl)
  have hs : 0 < S.toReal := ENNReal.toReal_pos hS0 hSt
  have ha : 0 < D.toReal := ENNReal.toReal_pos hD0.ne' hDt.ne
  have hl' := ENNReal.toReal_mono hDt.ne hl
  have hu' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt) hu
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hl'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hu'
  have h3 : Real.log ((3 : ℝ) ^ (-(γ * q * N))) = -(γ * q * N) * Real.log 3 :=
    Real.log_rpow (by norm_num) _
  have hlog : ∀ (a e : ℝ), 0 < a →
      Real.log (a * ((N : ℝ) + 3) ^ e * (3 : ℝ) ^ (-(γ * q * N)) * S.toReal) =
        Real.log a + e * Real.log ((N : ℝ) + 3) - γ * q * N * Real.log 3 + Real.log S.toReal :=
    fun a e ha ↦ by
    rw [Real.log_mul (by positivity) hs.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul ha.ne' (by positivity), Real.log_rpow hx3, h3]
    ring
  have hL := Real.log_le_log (by positivity) hl'
  have hU := Real.log_le_log ha hu'
  rw [hlog c _ hc] at hL
  rw [hlog C _ hC] at hU
  have hlog4 : 1 < Real.log ((N : ℝ) + 2) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h32 : Real.log ((N : ℝ) + 3) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    rw [← Real.log_rpow (by linarith)]
    refine Real.log_le_log hx3 ?_
    rw [Real.rpow_two]
    nlinarith
  have h3p : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  have e1 := neg_abs_le (Real.log c)
  have e2 := le_abs_self (Real.log C)
  have e3 := le_abs_self (Real.log c)
  have e4 := neg_abs_le (Real.log C)
  have a1 := abs_nonneg (Real.log c)
  have a2 := abs_nonneg (Real.log C)
  rw [abs_le]
  have p1 : -(12 * q) * Real.log ((N : ℝ) + 3) ≥ -(24 * q) * Real.log ((N : ℝ) + 2) := by
    nlinarith
  have p2 : 24 * q * Real.log ((N : ℝ) + 3) ≤ 48 * q * Real.log ((N : ℝ) + 2) := by
    nlinarith
  have p3 : |Real.log c| ≤ |Real.log c| * Real.log ((N : ℝ) + 2) := le_mul_of_one_le_right a1 hlog4.le
  have p4 : |Real.log C| ≤ |Real.log C| * Real.log ((N : ℝ) + 2) := le_mul_of_one_le_right a2 hlog4.le
  constructor <;> nlinarith

theorem exdiss_tendsto {D S : ℕ → ℝ} {γ q K ξ : ℝ}
    (hb : ∀ k : ℕ, |Real.log (D k) - Real.log (S k) + γ * q * ((k : ℝ) + 2) * Real.log 3| ≤
      K * Real.log ((k : ℝ) + 4))
    (hg : Tendsto (fun k : ℕ ↦ Real.logb 3 (S k) / ((k : ℝ) + 2)) atTop (𝓝 ξ)) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 (D k) / ((k : ℝ) + 2)) atTop (𝓝 (ξ - γ * q)) := by
  have hn : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 2 := fun k ↦ by positivity
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have he : Tendsto (fun k : ℕ ↦ (Real.log (D k) - Real.log (S k) + γ * q * ((k : ℝ) + 2) * Real.log 3) /
      (Real.log 3 * ((k : ℝ) + 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ K * (Real.logb 3 ((k : ℝ) + 4) / ((k : ℝ) + 2)))
      (fun k ↦ ?_) (by simpa using extwo_logb_div_tendsto.const_mul K)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hl3 (hn k)), div_le_iff₀ (mul_pos hl3 (hn k))]
    refine (hb k).trans (le_of_eq ?_)
    simp only [Real.logb]
    field_simp
  have := (hg.sub_const (γ * q)).add he
  rw [add_zero] at this
  refine this.congr fun k ↦ ?_
  simp only [Real.logb]
  field_simp
  ring

end IntermittentField
