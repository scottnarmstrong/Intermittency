module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units

/-! # Neumann inversion with a quarter-norm perturbation -/

public section

namespace SpontaneousStochasticity.Compare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- In a real Banach space, the identity plus a quarter-norm perturbation has
a unique preimage of every load. The same proof applies on any closed invariant
subspace, by taking that subspace as the ambient Banach space. -/
theorem existsUnique_comparison_neumann (T : E →L[ℝ] E) (hT : ‖T‖ ≤ 1 / 4) (b : E) :
    ∃ x : E, x + T x = b ∧ ‖x‖ ≤ (4 / 3) * ‖b‖ ∧
      ∀ y : E, y + T y = b → y = x := by
  have hsmall : ‖-T‖ < 1 := by rw [norm_neg]; exact hT.trans_lt (by norm_num)
  let u := Units.oneSub (-T) hsmall
  have hu : (u : E →L[ℝ] E) = 1 + T := by rw [Units.val_oneSub, sub_neg_eq_add]
  let x := (↑u⁻¹ : E →L[ℝ] E) b
  have hsolve : x + T x = b := by
    change (1 + T : E →L[ℝ] E) x = b
    rw [← hu]
    change ((u : E →L[ℝ] E) * (↑u⁻¹ : E →L[ℝ] E)) b = b
    rw [Units.mul_inv]
    rfl
  have hx : ‖x‖ ≤ ‖b‖ + (1 / 4) * ‖x‖ := by
    calc
      ‖x‖ = ‖b - T x‖ := by rw [← hsolve, add_sub_cancel_right]
      _ ≤ ‖b‖ + ‖T x‖ := norm_sub_le _ _
      _ ≤ ‖b‖ + (1 / 4) * ‖x‖ := add_le_add_right
        ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) _
  refine ⟨x, hsolve, by linarith only [hx], fun y hy => ?_⟩
  have huy : (u : E →L[ℝ] E) y = b := hu ▸ hy
  change y = (↑u⁻¹ : E →L[ℝ] E) b
  rw [← huy]
  change y = ((↑u⁻¹ : E →L[ℝ] E) * (u : E →L[ℝ] E)) y
  rw [Units.inv_mul]
  rfl

end SpontaneousStochasticity.Compare
