module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Summability of the energy series

The series `∑_n 3^{α(n+3)} 3^d d^2 3^{-nd} 𝒟_2(n+2)` converges for `α < δ = d + 2γ - ξ_4`, when
`log 𝒟_2(n+2) = log 𝒮_4(n+2) - 2γ (n+2) log 3 + O(log n)` and `n^{-1} log_3 𝒮_4 → ξ_4`
(`sections/08-exponents.tex:313`: "the right side of (e.ex.sq) times `3^{αN}` is summable").
-/

public section

open Filter Topology
open scoped ENNReal

namespace IntermittentField.Dimension

/-- A geometric series with a polynomial factor is summable. -/
theorem summable_poly_geometric (k : ℕ) (K : ℝ) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    Summable fun n : ℕ => K * (((n : ℝ) + 4) ^ k * r ^ n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k (r := r) (by rwa [Real.norm_of_nonneg hr0.le])
  have h4 := (summable_nat_add_iff 4).2 h
  refine (h4.mul_left (K * (r ^ 4)⁻¹)).congr fun n => ?_
  push_cast
  rw [pow_add]
  field_simp

/-- The energy series converges for `α < δ`. -/
theorem decay_summable (d : ℕ) {α γ ξ Cp : ℝ} (hδ : α < d + 2 * γ - ξ)
    (Dr Sx : ℕ → ℝ) (hDr : ∀ n, 0 < Dr n)
    (hbd : ∀ n : ℕ, |Real.log (Dr n) - Real.log (Sx n) + 2 * γ * ((n : ℝ) + 2) * Real.log 3| ≤
      Cp * Real.log ((n : ℝ) + 2 + 2))
    (hlim : Tendsto (fun n : ℕ => Real.logb 3 (Sx n) / ((n : ℝ) + 2)) atTop (𝓝 ξ)) :
    Summable fun n : ℕ => (3 : ℝ) ^ (α * ((n : ℝ) + 3)) * 3 ^ d *
      ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) * Dr n := by
  set L := Real.log 3 with hL
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have h3 : (3 : ℝ) = Real.exp L := (Real.exp_log (by norm_num)).symm
  have hCp : 0 ≤ Cp := by
    have h := (abs_nonneg _).trans (hbd 0)
    have : 0 < Real.log (((0 : ℕ) : ℝ) + 2 + 2) := Real.log_pos (by norm_num)
    by_contra hc
    push Not at hc
    nlinarith
  set ε : ℝ := (d + 2 * γ - ξ - α) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by linarith : ξ < ξ + ε)))
  set k : ℕ := ⌈Cp⌉₊ with hk
  have hCk : Cp ≤ k := Nat.le_ceil Cp
  set c1 : ℝ := α * 3 + d + 2 * (ξ + ε - 2 * γ) with hc1
  set r : ℝ := Real.exp (-(L * ε)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; nlinarith
  have hy := summable_poly_geometric k ((d : ℝ) ^ 2 * Real.exp (L * c1)) hr0 hr1
  refine (summable_nat_add_iff n0).1 (Summable.of_nonneg_of_le (fun n => by have := hDr (n + n0); positivity)
    (fun n => ?_) ((summable_nat_add_iff n0).2 hy))
  set m : ℕ := n + n0 with hm
  have hmn0 : n0 ≤ m := by omega
  have hS : Real.log (Sx m) ≤ (ξ + ε) * ((m : ℝ) + 2) * L := by
    have := hn0 m hmn0
    rw [Real.logb, div_div, div_lt_iff₀ (by positivity)] at this
    nlinarith
  have hb := (abs_le.1 (hbd m)).2
  have hlogD : Real.log (Dr m) ≤ (ξ + ε - 2 * γ) * ((m : ℝ) + 2) * L + Cp * Real.log ((m : ℝ) + 2 + 2) := by
    nlinarith
  have hD : Dr m ≤ Real.exp ((ξ + ε - 2 * γ) * ((m : ℝ) + 2) * L) *
      ((m : ℝ) + 4) ^ k := by
    calc Dr m = Real.exp (Real.log (Dr m)) := (Real.exp_log (hDr m)).symm
      _ ≤ Real.exp ((ξ + ε - 2 * γ) * ((m : ℝ) + 2) * L + Cp * Real.log ((m : ℝ) + 2 + 2)) :=
          Real.exp_le_exp.2 hlogD
      _ ≤ Real.exp ((ξ + ε - 2 * γ) * ((m : ℝ) + 2) * L + k * Real.log ((m : ℝ) + 2 + 2)) := by
          have := mul_le_mul_of_nonneg_right hCk (Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 2 + 2 by
            linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
          exact Real.exp_le_exp.2 (by linarith)
      _ = _ := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]
          ring_nf
  have e1 : (3 : ℝ) ^ (α * ((m : ℝ) + 3)) = Real.exp (L * (α * ((m : ℝ) + 3))) :=
    Real.rpow_def_of_pos (by norm_num) _
  have e2 : (3 : ℝ) ^ d = Real.exp (d * L) := by
    calc (3 : ℝ) ^ d = (Real.exp L) ^ d := by rw [← h3]
      _ = _ := (Real.exp_nat_mul L d).symm
  have e3 : ((3 : ℝ) ^ (m * d))⁻¹ = Real.exp (-((m : ℝ) * d * L)) := by
    rw [Real.exp_neg]
    congr 1
    calc (3 : ℝ) ^ (m * d) = (Real.exp L) ^ (m * d) := by rw [← h3]
      _ = Real.exp (((m * d : ℕ) : ℝ) * L) := (Real.exp_nat_mul L (m * d)).symm
      _ = _ := by push_cast; ring_nf
  have hexp : Real.exp (L * (α * ((m : ℝ) + 3))) * Real.exp (d * L) * Real.exp (-((m : ℝ) * d * L)) *
      Real.exp ((ξ + ε - 2 * γ) * ((m : ℝ) + 2) * L) = Real.exp (L * c1) * r ^ m := by
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hc1, hε]
    ring
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  calc (3 : ℝ) ^ (α * ((m : ℝ) + 3)) * 3 ^ d * ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (m * d))⁻¹) * Dr m
      = (d : ℝ) ^ 2 * (Real.exp (L * (α * ((m : ℝ) + 3))) * Real.exp (d * L) *
          Real.exp (-((m : ℝ) * d * L))) * Dr m := by rw [e1, e2, e3]; ring
    _ ≤ (d : ℝ) ^ 2 * (Real.exp (L * (α * ((m : ℝ) + 3))) * Real.exp (d * L) *
          Real.exp (-((m : ℝ) * d * L))) * (Real.exp ((ξ + ε - 2 * γ) * ((m : ℝ) + 2) * L) *
            ((m : ℝ) + 4) ^ k) := by gcongr
    _ = (d : ℝ) ^ 2 * (Real.exp (L * (α * ((m : ℝ) + 3))) * Real.exp (d * L) *
          Real.exp (-((m : ℝ) * d * L)) * Real.exp ((ξ + ε - 2 * γ) * ((m : ℝ) + 2) * L)) *
            ((m : ℝ) + 4) ^ k := by ring
    _ = (d : ℝ) ^ 2 * Real.exp (L * c1) * (((m : ℝ) + 4) ^ k * r ^ m) := by rw [hexp]; ring

end IntermittentField.Dimension
