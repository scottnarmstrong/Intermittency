module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-! # The size of the fluctuation of a block

Section 11, Step 6c (`12-order.tex:298–301`): the elementary bounds which put the size
`√(N log (4d/η))` of the fluctuation of a block of `N` shells, `η = δ (1 - δ)^{N + a}`, into the
form `(√(2δ) + ϰ) (N + a)` with `ϰ = √(log (4d/δ)/(N + a))`, as in (e.ord6.fluc).
-/

public section

namespace QuenchedIntermittency.OrderTiltEvent

/-- `log (D/(δ (1-δ)^R)) ≤ log (D/δ) + 2 δ R`. -/
theorem log_div_blockWeight_le {D δ : ℝ} (hD : 0 < D) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (R : ℕ) :
    Real.log (D / (δ * (1 - δ) ^ R)) ≤ Real.log (D / δ) + 2 * δ * R := by
  have h1 : 0 < 1 - δ := by linarith [hδ.2]
  have h2 : -Real.log (1 - δ) ≤ 2 * δ := by
    have h3 := Real.one_sub_inv_le_log_of_pos h1
    have h4 : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith only [hδ.1, hδ.2]
    linarith only [h3, h4]
  rw [← div_div, Real.log_div (div_pos hD hδ.1).ne' (pow_pos h1 R).ne', Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) R)]

/-- The hypothesis on the length of a block holds if `N ≥ log (D/δ) + a`. -/
theorem log_div_blockWeight_le_two_mul {D δ : ℝ} (hD : 0 < D) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (N a : ℕ) (hN : Real.log (D / δ) + a ≤ N) :
    Real.log (D / (δ * (1 - δ) ^ (N + a))) ≤ 2 * (N : ℝ) := by
  have h := log_div_blockWeight_le hD hδ (N + a)
  have h1 : 2 * δ * ((N + a : ℕ) : ℝ) ≤ 1 * ((N + a : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [hδ.2]) (Nat.cast_nonneg _)
  push_cast at h h1
  linarith only [h, h1, hN]

/-- **The size of the fluctuation**: `√(N log (D/η)) ≤ (√(2δ) + √(log (D/δ)/(N + a))) (N + a)`. -/
theorem sqrt_mul_log_div_blockWeight_le {D δ : ℝ} (hD : 1 ≤ D)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (N a : ℕ) (hN : 0 < N) :
    Real.sqrt (N * Real.log (D / (δ * (1 - δ) ^ (N + a)))) ≤
      (Real.sqrt (2 * δ) + Real.sqrt (Real.log (D / δ) / (N + a))) * (N + a) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set R : ℝ := N + a with hR
  have hR0 : 0 < R := by positivity
  have hΛ : 0 ≤ Real.log (D / δ) :=
    Real.log_nonneg ((one_le_div hδ.1).2 (by linarith [hδ.2]))
  have h := log_div_blockWeight_le (zero_lt_one.trans_le hD) hδ (N + a)
  push_cast at h
  rw [← hR] at h
  have h1 := Real.sq_sqrt (show 0 ≤ 2 * δ by linarith [hδ.1])
  have h2 := Real.sq_sqrt (div_nonneg hΛ hR0.le)
  set x := Real.sqrt (2 * δ)
  set y := Real.sqrt (Real.log (D / δ) / R)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have h3 : y ^ 2 * R = Real.log (D / δ) := by rw [h2]; field_simp
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h4 : 0 ≤ Real.log (D / δ) + 2 * δ * R := by have := hδ.1; positivity
  calc (N : ℝ) * Real.log (D / (δ * (1 - δ) ^ (N + a)))
      ≤ N * (Real.log (D / δ) + 2 * δ * R) := mul_le_mul_of_nonneg_left h hN'.le
    _ ≤ R * (Real.log (D / δ) + 2 * δ * R) :=
        mul_le_mul_of_nonneg_right (by rw [hR]; linarith) h4
    _ = (x ^ 2 + y ^ 2) * R ^ 2 := by rw [← h3, ← h1]; ring
    _ ≤ (x ^ 2 + y ^ 2 + 2 * (x * y)) * R ^ 2 := by
        have : 0 ≤ x * y := mul_nonneg hx hy
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

end QuenchedIntermittency.OrderTiltEvent
