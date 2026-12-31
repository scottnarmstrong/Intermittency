module

public import SpontaneousStochasticity.Gain.SpectralBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact interval constants at unit normalized viscosity -/

public section

namespace SpontaneousStochasticity.Gain

open ContinuousLinearMap
open scoped InnerProductSpace Ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At unit normalized viscosity the diffusivity term lies between the
variance divided by 1.01 and the variance. -/
theorem comparison_reference_diffusivity_bounds (T : E →L[ℝ] E)
    (hT : star T = -T) (hbound : ‖T‖ ≤ 1 / 10) (b : E) :
    ‖b‖ ^ 2 / (101 / 100) ≤ ⟪b, comparisonResolvent T 1 b⟫_ℝ ∧
      ⟪b, comparisonResolvent T 1 b⟫_ℝ ≤ ‖b‖ ^ 2 := by
  let u := comparisonResolvent T 1 b
  have he : u + T u = b := by
    have hu := congrArg (fun L : E →L[ℝ] E => L b)
      (Ring.mul_inverse_cancel _ (comparison_skew_shift_isUnit T hT zero_lt_one))
    simpa only [one_smul, mul_apply_eq_comp, add_apply, one_apply_eq_self,
      u, comparisonResolvent] using hu
  have hnorm : ‖b‖ ^ 2 = ‖u‖ ^ 2 + ‖T u‖ ^ 2 := by
    rw [← he, norm_add_sq_real, real_inner_comm (T u) u, comparison_skew_inner_self T hT,
      mul_zero, add_zero]
  have hT₂ := pow_le_pow_left₀ (norm_nonneg (T u))
    ((T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg u))) 2
  rw [comparisonResolvent_inner T hT zero_lt_one, one_mul,
    ← comparisonResolvent_norm_sq T hT zero_lt_one]
  change ‖b‖ ^ 2 / (101 / 100) ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ ‖b‖ ^ 2
  constructor
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 101 / 100)]
    nlinarith only [hnorm, hT₂]
  · linarith only [hnorm, sq_nonneg ‖T u‖]

/-- At unit normalized viscosity the derivative deficit is between
0.97 times the clipped variance and the clipped variance. -/
theorem comparison_reference_derivative_bounds (T : E →L[ℝ] E)
    (hT : star T = -T) (hbound : ‖T‖ ≤ 1 / 10) (b : E) :
    (97 / 100) * ‖b‖ ^ 2 ≤ ⟪b, (comparisonResolvent T 1 ^ 2) b⟫_ℝ ∧
      ⟪b, (comparisonResolvent T 1 ^ 2) b⟫_ℝ ≤ ‖b‖ ^ 2 := by
  let A := star T * T
  let w := comparisonPositiveResolvent T 1 b
  have hw : w + A w = b := by
    let L : E →L[ℝ] E := (1 : ℝ) ^ 2 • 1 + A
    have h := congrArg (fun M : E →L[ℝ] E => M b)
      (Ring.mul_inverse_cancel L (comparison_positive_shift_isUnit T zero_lt_one))
    change (L * L⁻¹ʳ) b = b at h
    simpa only [mul_apply_eq_comp, L, one_pow, one_smul, add_apply,
      one_apply_eq_self, w, comparisonPositiveResolvent, A] using h
  have hr : comparisonResolvent T 1 b = w - T w := by
    change (1 • (1 : E →L[ℝ] E) + T)⁻¹ʳ b = _
    rw [comparison_skew_inverse_factor T hT zero_lt_one, mul_apply_eq_comp,
      one_smul, sub_apply, one_apply_eq_self]
    rfl
  have hs : star (comparisonResolvent T 1) b = w + T w := by
    rw [comparisonResolvent_star T hT]
    have hn : star (-T) = -(-T) := by rw [star_neg, hT]
    change (1 • (1 : E →L[ℝ] E) + -T)⁻¹ʳ b = _
    rw [comparison_skew_inverse_factor (-T) hn zero_lt_one, mul_apply_eq_comp,
      star_neg, neg_mul_neg, one_smul, sub_neg_eq_add, add_apply, one_apply_eq_self]
    rfl
  have hform : ⟪b, (comparisonResolvent T 1 ^ 2) b⟫_ℝ = ‖w‖ ^ 2 - ‖T w‖ ^ 2 := by
    rw [pow_two, mul_apply_eq_comp, ← adjoint_inner_left, ← star_eq_adjoint,
      hr, hs, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_comm w (T w),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hA : ‖A‖ ≤ 1 / 100 := by
    calc
      _ ≤ ‖T‖ * ‖T‖ := by simpa only [A, hT, norm_neg] using norm_mul_le (star T) T
      _ ≤ (1 / 10 : ℝ) * (1 / 10) := mul_le_mul hbound hbound (norm_nonneg T) (by norm_num)
      _ = _ := by norm_num
  have hupper : ‖b‖ ≤ (101 / 100) * ‖w‖ := by
    calc
      _ = ‖w + A w‖ := congrArg norm hw.symm
      _ ≤ ‖w‖ + ‖A w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + (1 / 100) * ‖w‖ :=
        add_le_add_right ((A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg w))) _
      _ = _ := by ring
  have hnorm : ‖w‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    conv_rhs => rw [← hw, norm_add_sq_real, real_inner_comm (A w) w]
    change ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + 2 * ⟪(star T * T) w, w⟫_ℝ + ‖A w‖ ^ 2
    rw [comparison_star_mul_inner]
    linarith only [sq_nonneg ‖T w‖, sq_nonneg ‖A w‖]
  have hu := pow_le_pow_left₀ (norm_nonneg b) hupper 2
  have ht := pow_le_pow_left₀ (norm_nonneg (T w))
    ((T.le_opNorm w).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg w))) 2
  rw [hform]
  constructor
  · nlinarith only [hu, ht, sq_nonneg ‖w‖]
  · linarith only [hnorm, sq_nonneg ‖T w‖]

end SpontaneousStochasticity.Gain
