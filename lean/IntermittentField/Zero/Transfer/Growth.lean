module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Transfer of limits: polynomial growth bookkeeping

A continuous function of polynomial growth is bounded by `C (1 + ‖x‖ ^ p)` with `C ≥ 0` and
`p ≥ 1`, and then `(‖g x‖ + ‖g y‖)²` is controlled by moments of order `2p`.
-/

public section

open scoped ENNReal

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous function of polynomial growth has a growth bound with `C ≥ 0` and `p ≥ 1`. -/
theorem zlim_exists_growth {g : E → ℝ} (hg : Continuous g)
    (h : ∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) :
    ∃ C p : ℝ, 0 ≤ C ∧ 1 ≤ p ∧ ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ p) := by
  obtain ⟨Cg, q, hq⟩ := h
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max |Cg| (max B 0), max q 1, le_trans (le_max_right _ _) (le_max_right _ _), le_max_right _ _,
    fun x ↦ ?_⟩
  have hC : 0 ≤ max |Cg| (max B 0) := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : 0 ≤ ‖x‖ ^ (max q 1) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hx : ‖x‖ ≤ 1
  · have := hB x (by simpa using hx)
    rw [Real.norm_eq_abs] at this
    calc |g x| ≤ max B 0 := this.trans (le_max_left _ _)
      _ ≤ max |Cg| (max B 0) := le_max_right _ _
      _ ≤ _ := by nlinarith
  · rw [not_le] at hx
    have h2 : ‖x‖ ^ q ≤ ‖x‖ ^ (max q 1) := Real.rpow_le_rpow_of_exponent_le hx.le (le_max_left _ _)
    have h0 : 0 ≤ ‖x‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
    calc |g x| ≤ Cg * (1 + ‖x‖ ^ q) := hq x
      _ ≤ |Cg| * (1 + ‖x‖ ^ q) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |Cg| * (1 + ‖x‖ ^ (max q 1)) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The pointwise `L²` bound: `(‖g x‖ + ‖g y‖)² ≤ 4 C² (2 + ‖x‖^{2p} + ‖y‖^{2p})`. -/
theorem zlim_enorm_add_sq_le {g : E → ℝ} {C p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ p)) (x y : E) :
    (‖g x‖ₑ + ‖g y‖ₑ) ^ 2 ≤
      ENNReal.ofReal (4 * C ^ 2) * (2 + ‖x‖ₑ ^ (2 * p) + ‖y‖ₑ ^ (2 * p)) := by
  set t := ‖x‖ ^ p with ht
  set u := ‖y‖ ^ p with hu
  have ht0 : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
  have hu0 : 0 ≤ u := Real.rpow_nonneg (norm_nonneg _) _
  have h2x : ‖x‖ ^ (2 * p) = t ^ 2 := by
    rw [mul_comm, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  have h2y : ‖y‖ ^ (2 * p) = u ^ 2 := by
    rw [mul_comm, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  have hx := hb x
  have hy := hb y
  have hreal : (|g x| + |g y|) ^ 2 ≤ 4 * C ^ 2 * (2 + t ^ 2 + u ^ 2) := by
    have h1 : |g x| ^ 2 ≤ (C * (1 + t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 : |g y| ^ 2 ≤ (C * (1 + u)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
    have h3 : (C * (1 + t)) ^ 2 ≤ 2 * C ^ 2 * (1 + t ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1 - t))]
    have h4 : (C * (1 + u)) ^ 2 ≤ 2 * C ^ 2 * (1 + u ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1 - u))]
    nlinarith [sq_nonneg (|g x| - |g y|)]
  have e1 : ‖x‖ₑ ^ (2 * p) = ENNReal.ofReal (‖x‖ ^ (2 * p)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  have e2 : ‖y‖ₑ ^ (2 * p) = ENNReal.ofReal (‖y‖ ^ (2 * p)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  rw [e1, e2, h2x, h2y, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add
    (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end IntermittentField
