module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Tree data: the clock `τ` and the lengths `ℓ_ij` of Theorem 3.6(iv)

Source: `sections/07-pf-composition.tex:77` (`01-statements.tex:309`). With
`γ(r) = γ / (1 + ρ e^{2γr})` and `τ(u) = ∫_0^u γ(r) dr`: `0 ≤ τ(b) - τ(a) ≤ γ (b - a)` for `a ≤ b`,
and the lengths `ℓ_ij = log₊ (1 / (|x_i - x_j| ∨ e^{-u_i} ∨ e^{-u_j}))` satisfy `ℓ_ii = u_i`,
`ℓ_ij = ℓ_ji`, `ℓ_ij ≤ u_i`, and `ℓ_ij ∧ ℓ_jk - log 2 ≤ ℓ_ik`. -/

@[expose] public section

open MeasureTheory Real

namespace MatrixChaos

/-- For `γ > 0`, `ρ ≥ 0` and `a ≤ b`: `0 ≤ τ(b) - τ(a) ≤ γ (b - a)`, where
`τ(u) = ∫_0^u γ / (1 + ρ e^{2γr}) dr`. -/
theorem treeData_tau_sub_mem {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ (∫ r in (0 : ℝ)..b, γ / (1 + ρ * exp (2 * γ * r))) -
        ∫ r in (0 : ℝ)..a, γ / (1 + ρ * exp (2 * γ * r)) ∧
      (∫ r in (0 : ℝ)..b, γ / (1 + ρ * exp (2 * γ * r))) -
        (∫ r in (0 : ℝ)..a, γ / (1 + ρ * exp (2 * γ * r))) ≤ γ * (b - a) := by
  have hpos : ∀ r : ℝ, 0 < 1 + ρ * exp (2 * γ * r) := fun r => by positivity
  have hcont : Continuous fun r : ℝ => γ / (1 + ρ * exp (2 * γ * r)) :=
    continuous_const.div (by fun_prop) fun r => (hpos r).ne'
  have hint := fun x y => hcont.intervalIntegrable (μ := volume) x y
  rw [intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)]
  refine ⟨intervalIntegral.integral_nonneg hab fun r _ => by have := hpos r; positivity, ?_⟩
  have : ∫ r in a..b, γ / (1 + ρ * exp (2 * γ * r)) ≤ ∫ _r in a..b, γ :=
    intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const fun r _ =>
      div_le_self hγ.le (by have := exp_pos (2 * γ * r); nlinarith [mul_nonneg hρ this.le])
  simpa [mul_comm] using this

private lemma posLog_exp_eq {a : ℝ} (ha : 0 ≤ a) : log⁺ (exp a) = a := by
  rw [posLog_eq_log (by rw [abs_of_pos (exp_pos a)]; exact one_le_exp ha), log_exp]

/-- `ℓ_ii = u_i` when `u_i ≥ 0`. -/
theorem treeData_ell_self {E : Type*} [SeminormedAddCommGroup E] (x : E) {a : ℝ} (ha : 0 ≤ a) :
    log⁺ (1 / max (max ‖x - x‖ (exp (-a))) (exp (-a))) = a := by
  rw [sub_self, norm_zero, max_eq_right (exp_pos _).le, max_self, one_div, ← exp_neg, neg_neg,
    posLog_exp_eq ha]

/-- `ℓ_ij = ℓ_ji`. -/
theorem treeData_ell_comm {E : Type*} [SeminormedAddCommGroup E] (x y : E) (a b : ℝ) :
    log⁺ (1 / max (max ‖x - y‖ (exp (-a))) (exp (-b))) =
      log⁺ (1 / max (max ‖y - x‖ (exp (-b))) (exp (-a))) := by
  rw [norm_sub_rev, max_right_comm]

/-- `ℓ_ij ≤ u_i`. -/
theorem treeData_ell_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : log⁺ (1 / max (max ‖x - y‖ (exp (-a))) (exp (-b))) ≤ a := by
  have hD : 0 < max (max ‖x - y‖ (exp (-a))) (exp (-b)) := lt_max_of_lt_right (exp_pos _)
  have h0 : 0 < 1 / max (max ‖x - y‖ (exp (-a))) (exp (-b)) := by positivity
  refine (posLog_le_posLog (by linarith) ?_).trans (posLog_exp_eq ha).le
  rw [div_le_iff₀ hD]
  calc (1 : ℝ) = exp a * exp (-a) := by rw [← exp_add]; simp
    _ ≤ exp a * max (max ‖x - y‖ (exp (-a))) (exp (-b)) := by
      gcongr; exact (le_max_right _ _).trans (le_max_left _ _)

/-- `ℓ_ij ∧ ℓ_jk - log 2 ≤ ℓ_ik`, by the triangle inequality. -/
theorem treeData_ell_triangle {E : Type*} [SeminormedAddCommGroup E] (x y z : E) (a b c : ℝ) :
    min (log⁺ (1 / max (max ‖x - y‖ (exp (-a))) (exp (-b))))
        (log⁺ (1 / max (max ‖y - z‖ (exp (-b))) (exp (-c)))) - log 2 ≤
      log⁺ (1 / max (max ‖x - z‖ (exp (-a))) (exp (-c))) := by
  set D₁ := max (max ‖x - y‖ (exp (-a))) (exp (-b)) with hD₁
  set D₂ := max (max ‖y - z‖ (exp (-b))) (exp (-c)) with hD₂
  set D₃ := max (max ‖x - z‖ (exp (-a))) (exp (-c)) with hD₃
  have h₁ : 0 < D₁ := lt_max_of_lt_right (exp_pos _)
  have h₂ : 0 < D₂ := lt_max_of_lt_right (exp_pos _)
  have h₃ : D₃ ≤ 2 * max D₁ D₂ := by
    refine max_le (max_le ?_ ?_) ?_
    · calc ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
        _ ≤ D₁ + D₂ := add_le_add ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_left _ _).trans (le_max_left _ _))
        _ ≤ 2 * max D₁ D₂ := by linarith [le_max_left D₁ D₂, le_max_right D₁ D₂]
    · have := (le_max_right (‖x - y‖) (exp (-a))).trans (le_max_left _ (exp (-b)))
      linarith [le_max_left D₁ D₂, exp_pos (-a)]
    · have := (le_max_right (‖y - z‖) (exp (-b))).trans (le_max_left _ (exp (-c)))
      have := le_max_right (max ‖y - z‖ (exp (-b))) (exp (-c))
      linarith [le_max_right D₁ D₂, exp_pos (-c)]
  have hM : 0 < max D₁ D₂ := lt_max_of_lt_left h₁
  have h₄ : min (log⁺ (1 / D₁)) (log⁺ (1 / D₂)) ≤ log⁺ (1 / max D₁ D₂) := by
    rcases le_total D₁ D₂ with h | h
    · rw [max_eq_right h]; exact min_le_right _ _
    · rw [max_eq_left h]; exact min_le_left _ _
  have h₅ : log⁺ (1 / max D₁ D₂) - log 2 ≤ log⁺ (1 / (2 * max D₁ D₂)) := by
    have : log (1 / (2 * max D₁ D₂)) = log (1 / max D₁ D₂) - log 2 := by
      rw [one_div, one_div, log_inv, log_inv, log_mul two_ne_zero hM.ne']; ring
    simp only [posLog_apply, this]
    rcases le_total 0 (log (1 / max D₁ D₂)) with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; linarith [log_nonneg (one_le_two (α := ℝ)), le_max_left 0 (log (1 / max D₁ D₂) - log 2)]
  have h₆ : log⁺ (1 / (2 * max D₁ D₂)) ≤ log⁺ (1 / D₃) := by
    have h₃pos : 0 < D₃ := lt_max_of_lt_right (exp_pos _)
    refine posLog_le_posLog (by have : 0 < 1 / (2 * max D₁ D₂) := by positivity
                                linarith) ?_
    exact one_div_le_one_div_of_le h₃pos h₃
  linarith
