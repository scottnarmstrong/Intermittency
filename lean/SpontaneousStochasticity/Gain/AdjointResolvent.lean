module

public import SpontaneousStochasticity.Gain.ScalarFormula
import Mathlib.Tactic.FieldSimp

/-! # The reversed stationary correction and two-viscosity pairing -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Ring

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

private theorem comparison_neg_skew {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) (hT : star T = -T) :
    star (-T) = -(-T) := by
  rw [star_neg, hT]

private theorem comparison_adjoint_projected_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) (hT : star T = -T)
    (x b : E) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    s • x + (-σ) • T x = -((-σ) • b) ↔ x = star (comparisonResolvent T (s / σ)) b := by
  let L : E →L[ℝ] E := (s / σ) • 1 + -T
  have hTneg := comparison_neg_skew T hT
  have hL : IsUnit L := comparison_skew_shift_isUnit (-T) hTneg (div_pos hs hσ)
  have hnorm (U : E) :
      s • U + (-σ) • T U = -((-σ) • b) ↔ L U = b := by
    have hc : σ • L U = s • U + (-σ) • T U := by
      change σ • ((s / σ) • U + -(T U)) = _
      rw [smul_add, smul_smul, mul_div_cancel₀ s hσ.ne', smul_neg, neg_smul]
    rw [← hc, neg_smul, neg_neg, smul_right_inj hσ.ne']
  have hu (U : E) : L U = b ↔ U = L⁻¹ʳ b := by
    constructor
    · intro h
      have hh := congrArg (fun x => L⁻¹ʳ x) h
      change (L⁻¹ʳ * L) U = _ at hh
      rw [Ring.inverse_mul_cancel _ hL, one_apply_eq_self] at hh
      exact hh
    · rintro rfl
      change (L * L⁻¹ʳ) b = _
      rw [Ring.mul_inverse_cancel _ hL, one_apply_eq_self]
  rw [comparisonResolvent_star T hT]
  exact (hnorm x).trans (hu x)

/-- The stationary correction for the transpose uses the adjoint resolvent
with the positive sign, as in sections/04-fixed-cutoff.tex:812. -/
theorem comparison_stationary_adjoint_resolvent (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (e : Vec d) (F : ComparisonL2 P) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let T : comparisonPot P →L[ℝ] comparisonPot P := comparisonCompression M
    let b := comparisonForcing M e
    Grad.IsShellStationaryGradient P (fun ω => (s • (1 : Mat d) + σ • B ω 0).transpose) e F ↔
      F = ((star (comparisonResolvent T (s / σ)) b : comparisonPot P) : ComparisonL2 P) := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let T : comparisonPot P →L[ℝ] comparisonPot P := comparisonCompression M
  let b := comparisonForcing M e
  have hT : star T = -T := comparisonCompression_skew hB hρ hbound
    (comparison_matrix_skew hskew)
  have ht : (fun ω => (s • (1 : Mat d) + σ • B ω 0).transpose) =
      fun ω => s • (1 : Mat d) + (-σ) • B ω 0 := by
    funext ω
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul,
      hskew, smul_neg, neg_smul]
  dsimp only
  have heq := comparison_stationary_equation hP hB hρ hbound s (-σ) e F
  dsimp only at heq
  rw [ht, heq]
  change (∃ U : comparisonPot P, (U : ComparisonL2 P) = F ∧ _) ↔
    F = ((star (comparisonResolvent T (s / σ))) b : comparisonPot P).val
  constructor
  · rintro ⟨U, rfl, hU⟩
    exact congrArg Subtype.val ((comparison_adjoint_projected_iff T hT U b hs hσ).mp hU)
  · intro h
    exact ⟨star (comparisonResolvent T (s / σ)) b, h.symm,
      (comparison_adjoint_projected_iff T hT _ b hs hσ).mpr rfl⟩

private theorem comparison_loaded_pair (hP : ShellLaw d gamma cstar P)
    (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1) (U V : comparisonPot P) :
    ⟪comparisonLoading P e + (U : ComparisonL2 P),
      comparisonLoading P e + ((-V : comparisonPot P) : ComparisonL2 P)⟫_ℝ =
      1 - ⟪U, V⟫_ℝ := by
  let c := comparisonLoading P e
  change ⟪c + U.val, c + (-V).val⟫_ℝ = _
  rw [inner_add_left, inner_add_right, inner_add_right, comparison_const_inner hP,
    comparison_const_inner_self e he, add_zero, real_inner_comm c U.val,
    comparison_const_inner hP, zero_add, Submodule.coe_neg, inner_neg_right]
  rfl

/-- The probability-space pairing of gradients at two positive viscosities
is the resolvent product quadratic form. -/
theorem comparison_adjoint_pairing (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {s₁ s₂ σ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hσ : 0 < σ)
    (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1) (Fstar F : ComparisonL2 P)
    (hFstar : Grad.IsShellStationaryGradient P
      (fun ω => (s₁ • (1 : Mat d) + σ • B ω 0).transpose) e Fstar)
    (hF : Grad.IsShellStationaryGradient P (fun ω => s₂ • (1 : Mat d) + σ • B ω 0) e F) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let T : comparisonPot P →L[ℝ] comparisonPot P := comparisonCompression M
    let b := comparisonForcing M e
    (∫ ω, ⟪HilbertVec.ofVec e + Fstar ω, HilbertVec.ofVec e + F ω⟫_ℝ ∂P.toMeasure) =
      1 - ⟪b, (comparisonResolvent T (s₁ / σ) * comparisonResolvent T (s₂ / σ)) b⟫_ℝ := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let T : comparisonPot P →L[ℝ] comparisonPot P := comparisonCompression M
  let b := comparisonForcing M e
  let c := comparisonLoading P e
  let U := star (comparisonResolvent T (s₁ / σ)) b
  let V := comparisonResolvent T (s₂ / σ) b
  dsimp only
  rw [← comparison_loading_inner e Fstar F,
    (comparison_stationary_adjoint_resolvent hP hB hρ hbound hskew hs₁ hσ e Fstar).mp hFstar,
    (comparison_stationary_resolvent hP hB hρ hbound hskew hs₂ hσ e F).mp hF]
  change ⟪c + U.val, c + (-V).val⟫_ℝ = _
  rw [comparison_loaded_pair hP e he U V]
  change 1 - ⟪star (comparisonResolvent T (s₁ / σ)) b, V⟫_ℝ = _
  rw [star_eq_adjoint, adjoint_inner_left, mul_apply_eq_comp]

end SpontaneousStochasticity.Gain
