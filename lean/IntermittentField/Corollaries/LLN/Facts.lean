module

public import AnomalousScaling.Frozen.Defs.tau
public import IntermittentField.Frozen.Defs.height
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Small facts for the law of large numbers (Corollary 3.12(a), `06:154`)

The polynomial bounds of `(g - c)²`; the molecular ratio decreases with the
scale; the height `H_m(m - 2)` vanishes. -/

public section

open AnomalousScaling

namespace IntermittentField.Corollaries.LLN

/-- `(1 + s^q)² ≤ 2 (1 + s^(2q))`. -/
theorem one_add_rpow_sq_le {s : ℝ} (hs : 0 ≤ s) (q : ℝ) :
    (1 + s ^ q) ^ 2 ≤ 2 * (1 + s ^ (2 * q)) := by
  have : s ^ (2 * q) = (s ^ q) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hs]; norm_cast
  rw [this]
  nlinarith [sq_nonneg (1 - s ^ q)]

/-- Subtracting a constant keeps a polynomial bound. -/
theorem abs_sub_le_growth {E : Type*} [NormedAddCommGroup E] {g : E → ℝ} {C q : ℝ} (c : ℝ)
    (h : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ q)) (x : E) :
    |g x - c| ≤ (|C| + |c|) * (1 + ‖x‖ ^ q) := by
  have h1 : 0 ≤ ‖x‖ ^ q := Real.rpow_nonneg (norm_nonneg x) q
  have := h x
  have h2 : C * (1 + ‖x‖ ^ q) ≤ |C| * (1 + ‖x‖ ^ q) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have h3 : |c| ≤ |c| * (1 + ‖x‖ ^ q) := le_mul_of_one_le_right (abs_nonneg c) (by linarith)
  calc |g x - c| ≤ |g x| + |c| := abs_sub _ _
    _ ≤ _ := by nlinarith

/-- The polynomial bound of `(g(x₁) - c)(g(x₂) - c)` on a triple of points. -/
theorem growth_pair {E : Type*} [NormedAddCommGroup E] {g : E → ℝ} {C q : ℝ} (hq : 0 ≤ q) (c : ℝ)
    (h : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ q)) (x : Fin 3 → E) :
    |(g (x 1) - c) * (g (x 2) - c)| ≤ (|C| + |c|) ^ 2 * 2 * (1 + ‖x‖ ^ (2 * q)) := by
  have hb : ∀ i, |g (x i) - c| ≤ (|C| + |c|) * (1 + ‖x‖ ^ q) := fun i ↦
    (abs_sub_le_growth c h (x i)).trans (mul_le_mul_of_nonneg_left
      (by gcongr; exact norm_le_pi_norm x i) (by positivity))
  rw [abs_mul]
  calc |g (x 1) - c| * |g (x 2) - c| ≤ ((|C| + |c|) * (1 + ‖x‖ ^ q)) * ((|C| + |c|) * (1 + ‖x‖ ^ q)) :=
        mul_le_mul (hb 1) (hb 2) (abs_nonneg _) (by positivity)
    _ = (|C| + |c|) ^ 2 * (1 + ‖x‖ ^ q) ^ 2 := by ring
    _ ≤ (|C| + |c|) ^ 2 * (2 * (1 + ‖x‖ ^ (2 * q))) :=
      mul_le_mul_of_nonneg_left (one_add_rpow_sq_le (norm_nonneg x) q) (sq_nonneg _)
    _ = _ := by ring

/-- The molecular ratio decreases with the scale. -/
theorem molecularRatio_anti {ν γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) {l l' : ℤ} (h : l ≤ l') :
    molecularRatio ν γ c l' ≤ molecularRatio ν γ c l := by
  unfold molecularRatio
  have h3 : (3 : ℝ) ^ (2 * γ * (l : ℝ)) ≤ (3 : ℝ) ^ (2 * γ * (l' : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left h3 hc.le)

/-- The height of the root cell is `0`: `H_m(m - 2) = 0`. -/
theorem height_sub_two (ν γ c : ℝ) (m : ℤ) : height ν γ c m (m - 2) = 0 := by
  have h : (m - (m - 2) - 2).toNat = 0 := by omega
  simp only [height, tau, h, Nat.cast_zero, mul_zero, Real.rpow_zero]
  by_cases h0 : 1 + molecularRatio ν γ c (m - 2 + 2) = 0
  · simp [add_comm]
  · rw [add_comm (molecularRatio ν γ c _) 1, div_self h0]
    simp

end IntermittentField.Corollaries.LLN
