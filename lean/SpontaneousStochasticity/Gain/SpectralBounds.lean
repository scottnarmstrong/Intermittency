module

public import SpontaneousStochasticity.Gain.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Tactic.Linarith

/-! # Quadratic-form bounds for the comparison resolvents -/

public section

namespace SpontaneousStochasticity.Gain

open ContinuousLinearMap
open scoped InnerProductSpace Ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The positive operator resolvent of the square of the skew comparison operator. -/
@[expose] noncomputable def comparisonPositiveResolvent (T : E →L[ℝ] E) (t : ℝ) :
    E →L[ℝ] E :=
  (t ^ 2 • (1 : E →L[ℝ] E) + star T * T)⁻¹ʳ

/-- Adjoint switches the orientation of the comparison resolvent. -/
theorem comparisonResolvent_star (T : E →L[ℝ] E) (hT : star T = -T) (t : ℝ) :
    star (comparisonResolvent T t) = comparisonResolvent (-T) t := by
  rw [comparisonResolvent, ← Ring.inverse_star, star_add, star_smul, star_one, star_trivial, hT]
  rfl

theorem comparisonResolvent_star_mul (T : E →L[ℝ] E) (hT : star T = -T) {t : ℝ}
    (ht : 0 < t) :
    star (comparisonResolvent T t) * comparisonResolvent T t = comparisonPositiveResolvent T t := by
  rw [comparisonResolvent_star T hT]
  change ((t • (1 : E →L[ℝ] E) + -T)⁻¹ʳ) * ((t • (1 : E →L[ℝ] E) + T)⁻¹ʳ) = _
  rw [← Ring.inverse_mul (.inl (comparison_skew_shift_isUnit T hT ht))]
  congr 1
  rw [add_mul, mul_add, mul_add, hT]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_neg, smul_smul, pow_two]
  rw [mul_neg, neg_mul]
  abel

theorem comparisonResolvent_norm_sq (T : E →L[ℝ] E) (hT : star T = -T) {t : ℝ}
    (ht : 0 < t) (b : E) :
    ‖comparisonResolvent T t b‖ ^ 2 = ⟪b, comparisonPositiveResolvent T t b⟫_ℝ := by
  rw [← comparisonResolvent_star_mul T hT ht, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right,
    real_inner_self_eq_norm_sq]

/-- The exact identity for the forward quadratic form of the resolvent. -/
theorem comparisonResolvent_inner (T : E →L[ℝ] E) (hT : star T = -T) {t : ℝ}
    (ht : 0 < t) (b : E) :
    ⟪b, comparisonResolvent T t b⟫_ℝ = t * ⟪b, comparisonPositiveResolvent T t b⟫_ℝ := by
  let L : E →L[ℝ] E := t • 1 + T
  let u := comparisonResolvent T t b
  have he : L u = b := by
    change (L * L⁻¹ʳ) b = _
    rw [Ring.mul_inverse_cancel _ (comparison_skew_shift_isUnit T hT ht), one_apply_eq_self]
  change ⟪b, u⟫_ℝ = _
  rw [← comparisonResolvent_norm_sq T hT ht b]
  conv_lhs => rw [← he]
  change ⟪t • u + T u, u⟫_ℝ = _
  rw [inner_add_left, comparison_skew_inner_self T hT, add_zero, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

private theorem comparison_commute_positiveResolvent (T : E →L[ℝ] E) (hT : star T = -T)
    {t : ℝ} (ht : 0 < t) : Commute T (comparisonPositiveResolvent T t) := by
  let L : E →L[ℝ] E := t ^ 2 • 1 + star T * T
  have hc : Commute T L := by
    dsimp only [L]
    rw [hT, neg_mul]
    exact ((Commute.one_right T).smul_right _).add_right
      (((Commute.refl T).mul_right (Commute.refl T)).neg_right)
  obtain ⟨U, hU⟩ := comparison_positive_shift_isUnit T ht
  change (U : E →L[ℝ] E) = L at hU
  change Commute T L⁻¹ʳ
  rw [← hU, Ring.inverse_unit]
  exact (hU.symm ▸ hc : Commute T (U : E →L[ℝ] E)).units_inv_right

/-- The square of the resolvent gives the exact derivative quadratic form. -/
theorem comparisonResolvent_square_inner (T : E →L[ℝ] E) (hT : star T = -T) {t : ℝ}
    (ht : 0 < t) (b : E) :
    ⟪b, (comparisonResolvent T t ^ 2) b⟫_ℝ =
      ⟪b, ((t ^ 2 • (1 : E →L[ℝ] E) - star T * T) *
        comparisonPositiveResolvent T t ^ 2) b⟫_ℝ := by
  let Q : E →L[ℝ] E := t • 1 - T
  let U := comparisonPositiveResolvent T t
  have hR : comparisonResolvent T t = Q * U := comparison_skew_inverse_factor T hT ht
  have hc := comparison_commute_positiveResolvent T hT ht
  have hQU : Commute Q U :=
    ((Commute.one_left U).smul_left t).sub_left hc
  have hU : star U = U := by
    change star ((t ^ 2 • (1 : E →L[ℝ] E) + star T * T)⁻¹ʳ) = _
    rw [← Ring.inverse_star, star_add, star_smul, star_trivial, star_one,
      star_mul, star_star]
    rfl
  have hskew : star (T * U ^ 2) = -(T * U ^ 2) := by
    rw [star_mul, star_pow, hU, hT, mul_neg, (hc.pow_right 2).eq]
  have hsq : Q ^ 2 = (t ^ 2 • (1 : E →L[ℝ] E) - star T * T) - (2 * t) • T := by
    rw [pow_two Q]
    dsimp only [Q]
    rw [sub_mul, mul_sub, mul_sub, hT, neg_mul, sub_neg_eq_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two,
      two_mul, add_smul]
    abel
  rw [hR, hQU.mul_pow, hsq, sub_mul, smul_mul_assoc, sub_apply, inner_sub_right,
    smul_apply, real_inner_smul_right,
    real_inner_comm ((T * U ^ 2) b) b, comparison_skew_inner_self _ hskew, mul_zero, sub_zero]

/-- The spectral interval follows from positivity and the operator norm bound. -/
theorem comparison_square_spectrum (T : E →L[ℝ] E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ‖T‖ ≤ ρ) :
    spectrum ℝ (star T * T) ⊆ Set.Icc (0 : ℝ) (ρ ^ 2) := by
  have hpos : (star T * T).IsPositive := by
    rw [star_eq_adjoint]
    exact isPositive_adjoint_comp_self T
  intro x hx
  have hx₀ := (SpectrumRestricts.nnreal_iff.mp hpos.spectrumRestricts) x hx
  refine ⟨hx₀, ?_⟩
  have hnorm := quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ _ hx)
  rw [Real.norm_eq_abs, abs_of_nonneg hx₀] at hnorm
  refine hnorm.trans ((norm_mul_le _ _).trans ?_)
  rw [star_eq_adjoint, adjoint.norm_map, pow_two]
  exact mul_le_mul hT hT (norm_nonneg _) hρ

end SpontaneousStochasticity.Gain
