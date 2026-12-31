module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Tactic.Linarith

/-! # Resolvents of bounded skew-adjoint operators -/

public section

namespace SpontaneousStochasticity.Gain

open ContinuousLinearMap
open scoped InnerProductSpace Ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem isUnit_of_quadratic_lower_bound (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x : E, c * ‖x‖ * ‖x‖ ≤ ⟪A x, x⟫_ℝ) : IsUnit A := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ (E := E)).comp A
  have hB : IsCoercive B := ⟨c, hc, hA⟩
  let U := hB.continuousLinearEquivOfBilin
  have hU : U.toContinuousLinearMap = A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    exact hB.continuousLinearEquivOfBilin_apply x y
  refine ⟨⟨A, U.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · rw [← hU]
    apply ContinuousLinearMap.ext
    exact U.apply_symm_apply
  · rw [← hU]
    apply ContinuousLinearMap.ext
    exact U.symm_apply_apply

/-- A skew-adjoint operator has vanishing real quadratic form. -/
theorem comparison_skew_inner_self (T : E →L[ℝ] E) (hT : star T = -T) (x : E) :
    ⟪T x, x⟫_ℝ = 0 := by
  have h := adjoint_inner_right T x x
  rw [← star_eq_adjoint, hT, neg_apply, inner_neg_right] at h
  have he := real_inner_comm x (T x)
  linarith only [h, he]

/-- Every strictly positive scalar shift of a skew-adjoint operator is invertible. -/
theorem comparison_skew_shift_isUnit (T : E →L[ℝ] E) (hT : star T = -T) {t : ℝ} (ht : 0 < t) :
    IsUnit (t • (1 : E →L[ℝ] E) + T) := by
  apply isUnit_of_quadratic_lower_bound _ ht
  intro x
  change t * ‖x‖ * ‖x‖ ≤ ⟪t • x + T x, x⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    comparison_skew_inner_self T hT, add_zero, pow_two, mul_assoc]

/-- The nonnegative part of the skew comparison operator has quadratic form
given by the squared norm of the skew operator. -/
theorem comparison_star_mul_inner (T : E →L[ℝ] E) (x : E) :
    ⟪(star T * T) x, x⟫_ℝ = ‖T x‖ ^ 2 := by
  change ⟪T.adjoint (T x), x⟫_ℝ = _
  rw [adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- A positive scalar shift of the squared skew operator is invertible. -/
theorem comparison_positive_shift_isUnit (T : E →L[ℝ] E) {t : ℝ} (ht : 0 < t) :
    IsUnit (t ^ 2 • (1 : E →L[ℝ] E) + star T * T) := by
  apply isUnit_of_quadratic_lower_bound _ (sq_pos_of_pos ht)
  intro x
  change t ^ 2 * ‖x‖ * ‖x‖ ≤ ⟪t ^ 2 • x + (star T * T) x, x⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    comparison_star_mul_inner, mul_assoc (t ^ 2), ← pow_two ‖x‖]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The normalized forward resolvent in sections/04-fixed-cutoff.tex:814. -/
theorem comparison_skew_inverse_factor (T : E →L[ℝ] E) (hT : star T = -T) {t : ℝ}
    (ht : 0 < t) :
    (t • (1 : E →L[ℝ] E) + T)⁻¹ʳ =
      (t • (1 : E →L[ℝ] E) - T) * (t ^ 2 • (1 : E →L[ℝ] E) + star T * T)⁻¹ʳ := by
  let P := t • (1 : E →L[ℝ] E) + T
  let Q := t • (1 : E →L[ℝ] E) - T
  let U := t ^ 2 • (1 : E →L[ℝ] E) + star T * T
  have hPQ : P * Q = U := by
    dsimp only [P, Q, U]
    rw [hT, add_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two, neg_mul]
    abel
  change P⁻¹ʳ = Q * U⁻¹ʳ
  calc
    P⁻¹ʳ = P⁻¹ʳ * 1 := (mul_one _).symm
    _ = P⁻¹ʳ * (P * (Q * U⁻¹ʳ)) := by
      rw [← mul_assoc P Q, hPQ, Ring.mul_inverse_cancel U (comparison_positive_shift_isUnit T ht)]
    _ = Q * U⁻¹ʳ := Ring.inverse_mul_cancel_left P _ (comparison_skew_shift_isUnit T hT ht)

end SpontaneousStochasticity.Gain
