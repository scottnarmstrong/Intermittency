module

public import SpontaneousStochasticity.Gain.Resolvent
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Scalar calculus for a skew-adjoint resolvent -/

public section

namespace SpontaneousStochasticity.Gain

open ContinuousLinearMap
open scoped InnerProductSpace Ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The forward resolvent on the stationary potential Hilbert space. -/
@[expose] noncomputable def comparisonResolvent (T : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (t • (1 : E →L[ℝ] E) + T)⁻¹ʳ

/-- The resolvent identity for two positive viscosities. -/
theorem comparisonResolvent_sub (T : E →L[ℝ] E) (hT : star T = -T)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    comparisonResolvent T t₂ - comparisonResolvent T t₁ =
      (t₁ - t₂) • (comparisonResolvent T t₁ * comparisonResolvent T t₂) := by
  let L (t : ℝ) := t • (1 : E →L[ℝ] E) + T
  have he : L t₁ - L t₂ = (t₁ - t₂) • (1 : E →L[ℝ] E) := by
    simp only [L, sub_smul]
    abel
  change (L t₂)⁻¹ʳ - (L t₁)⁻¹ʳ = (t₁ - t₂) • ((L t₁)⁻¹ʳ * (L t₂)⁻¹ʳ)
  have h₁ := comparison_skew_shift_isUnit T hT ht₁
  have h₂ := comparison_skew_shift_isUnit T hT ht₂
  calc
    _ = (L t₁)⁻¹ʳ * (L t₁ - L t₂) * (L t₂)⁻¹ʳ := by
      rw [mul_sub, sub_mul, Ring.inverse_mul_cancel _ h₁, one_mul, mul_assoc,
        Ring.mul_inverse_cancel _ h₂, mul_one]
    _ = _ := by rw [he, mul_smul_comm, mul_one, smul_mul_assoc]

/-- The derivative of the scalar resolvent term at a positive normalized
viscosity. -/
theorem hasDerivAt_comparisonResolvent_inner (T : E →L[ℝ] E) (hT : star T = -T)
    (b : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => ⟪b, comparisonResolvent T u b⟫_ℝ)
      (-⟪b, (comparisonResolvent T t * comparisonResolvent T t) b⟫_ℝ) t := by
  let L (u : ℝ) := u • (1 : E →L[ℝ] E) + T
  have hL : HasDerivAt L 1 t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (1 : E →L[ℝ] E)).add_const T
  obtain ⟨U, hU⟩ := comparison_skew_shift_isUnit T hT ht
  change (U : E →L[ℝ] E) = L t at hU
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hi
  have hd := hi.comp_hasDerivAt t hL
  have ha : (↑U⁻¹ : E →L[ℝ] E) = comparisonResolvent T t := by
    change (↑U⁻¹ : E →L[ℝ] E) = (L t)⁻¹ʳ
    rw [← hU, Ring.inverse_unit]
  have hD : HasDerivAt (comparisonResolvent T) (-(comparisonResolvent T t *
      comparisonResolvent T t)) t := by
    change HasDerivAt (Ring.inverse ∘ L) _ t
    simpa only [ha, neg_apply, mulLeftRight_apply, mul_one] using hd
  let B := (innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ E b)
  have h := B.hasFDerivAt.comp_hasDerivAt t hD
  change HasDerivAt (B ∘ comparisonResolvent T) _ t
  simpa only [B, comp_apply, innerSL_apply_apply, apply_apply, neg_apply, inner_neg_right] using h

end SpontaneousStochasticity.Gain
