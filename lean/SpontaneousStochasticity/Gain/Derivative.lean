module

public import SpontaneousStochasticity.Gain.ScalarFormula
import SpontaneousStochasticity.Gain.AdjointResolvent
import SpontaneousStochasticity.Gain.ClippedData
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! # Comparison differences and the viscosity derivative -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Filter ContinuousLinearMap Interfaces
open scoped ENNReal InnerProductSpace Ring Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

private theorem comparison_scaled_derivative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) (hT : star T = -T)
    (b : E) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    HasDerivAt (fun v => v + σ * ⟪b, comparisonResolvent T (v / σ) b⟫_ℝ)
      (1 - ⟪b, (comparisonResolvent T (s / σ) ^ 2) b⟫_ℝ) s := by
  have hdiv : HasDerivAt (fun v : ℝ => v / σ) (1 / σ) s :=
    (hasDerivAt_id s).div_const σ
  have hi := (hasDerivAt_comparisonResolvent_inner T hT b (div_pos hs hσ)).comp s hdiv
  have hh := (hasDerivAt_id s).add (hi.const_mul σ)
  have he (x : ℝ) : 1 + σ * (-x * (1 / σ)) = 1 - x := by
    field_simp
    ring
  convert hh using 1
  · rfl
  · rw [he, pow_two]

/-- The derivative quadratic form on the stationary potential space,
including its factorization through the positive resolvent. -/
theorem comparison_derivative_formula (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {σ : ℝ} (hσ : 0 < σ) (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    (F : ℝ → ComparisonL2 P) (hF : Gain.isComparisonGradientFamily P σ B e false F)
    {s : ℝ} (hs : 0 < s) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let T := comparisonCompression M
    let b := comparisonForcing M e
    let t := s / σ
    HasDerivAt (fun v => Gain.clippedEffectiveDiffusivity P σ B e v (F v))
      (1 - ⟪b, (comparisonResolvent T t ^ 2) b⟫_ℝ) s ∧
    ⟪b, (comparisonResolvent T t ^ 2) b⟫_ℝ =
      ⟪b, ((t ^ 2 • (1 : comparisonPot P →L[ℝ] comparisonPot P) - star T * T) * comparisonPositiveResolvent T t ^ 2) b⟫_ℝ := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let T := comparisonCompression M
  let b := comparisonForcing M e
  have hT : star T = -T :=
    comparisonCompression_skew hB hρ hbound (comparison_matrix_skew hskew)
  refine ⟨(comparison_scaled_derivative T hT b hs hσ).congr_of_eventuallyEq ?_,
    comparisonResolvent_square_inner T hT (div_pos hs hσ) b⟩
  filter_upwards [Ioi_mem_nhds hs] with v hv
  exact comparison_scalar_formula hP hB hρ hbound hskew hv hσ e he (F v) (hF v hv)

private theorem comparison_scalar_difference_core {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) (hT : star T = -T)
    (b : E) {s₁ s₂ σ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hσ : 0 < σ) :
    let R₁ := comparisonResolvent T (s₁ / σ)
    let R₂ := comparisonResolvent T (s₂ / σ)
    (s₂ + σ * ⟪b, R₂ b⟫_ℝ) - (s₁ + σ * ⟪b, R₁ b⟫_ℝ) =
      (s₂ - s₁) * (1 - ⟪b, (R₁ * R₂) b⟫_ℝ) := by
  let R₁ := comparisonResolvent T (s₁ / σ)
  let R₂ := comparisonResolvent T (s₂ / σ)
  have he : ⟪b, R₂ b⟫_ℝ - ⟪b, R₁ b⟫_ℝ =
      (s₁ / σ - s₂ / σ) * ⟪b, (R₁ * R₂) b⟫_ℝ := by
    rw [← inner_sub_right, ← sub_apply]
    change ⟪b, (comparisonResolvent T (s₂ / σ) - comparisonResolvent T (s₁ / σ)) b⟫_ℝ = _
    rw [comparisonResolvent_sub T hT (div_pos hs₁ hσ) (div_pos hs₂ hσ), smul_apply,
      real_inner_smul_right]
  have hc : σ * (s₁ / σ - s₂ / σ) = s₁ - s₂ := by
    rw [← sub_div, mul_div_cancel₀ _ hσ.ne']
  dsimp only
  change _ - _ = (s₂ - s₁) * (1 - ⟪b, (R₁ * R₂) b⟫_ℝ)
  calc
    _ = s₂ - s₁ + σ * (⟪b, R₂ b⟫_ℝ - ⟪b, R₁ b⟫_ℝ) := by ring
    _ = _ := by rw [he, ← mul_assoc, hc]; ring

/-- The two-viscosity difference and positive-viscosity derivative from
sections/04-fixed-cutoff.tex:801. Hypothesis: the statement of `p.comparison.field` (properties). -/
theorem comparisonDerivativeStmt_cond (h_properties : Compare.comparisonFieldPropertiesStmt) :
    Gain.comparisonDerivativeStmt := by
  intro d gamma cstar c1 P hP ν m h0 hblock ψ hψ
  dsimp only
  intro e he F Fstar hF hFstar
  let hd := (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension
  let h := Blocks.blockWidth c1 gamma
  let B := Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0)
  let σ : ℝ := effectiveDiffusivity P hP m ν
  obtain ⟨hB, hskew, hnorm, hρ, _⟩ :=
    comparison_clipped_operator_data_cond h_properties P hP ν m h0 hblock hd hψ
  let M := comparisonMultiplication (P := P) hB hρ hnorm
  let T := comparisonCompression M
  let b := comparisonForcing M e
  have hT : star T = -T :=
    comparisonCompression_skew hB hρ hnorm (comparison_matrix_skew hskew)
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  let S := fun s => Gain.clippedEffectiveDiffusivity P σ B e s (F s)
  change (∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → S s₂ - S s₁ = _) ∧
    (∀ s : ℝ, 0 < s → HasDerivAt S _ s)
  have hpair (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :=
    comparison_adjoint_pairing hP hB hρ hnorm hskew hs₁ hs₂ hσ e he (Fstar s₁) (F s₂)
      (by simpa only [Compare.comparisonCoefficient, Compare.comparisonOrient, ite_true] using
        hFstar s₁ hs₁) (hF s₂ hs₂)
  have hf (s : ℝ) (hs : 0 < s) : S s = s + σ * ⟪b, comparisonResolvent T (s / σ) b⟫_ℝ :=
    comparison_scalar_formula hP hB hρ hnorm hskew hs hσ e he (F s) (hF s hs)
  constructor
  · intro s₁ s₂ hs₁ hs₂
    rw [hf s₂ hs₂, hf s₁ hs₁]
    have hp := hpair s₁ s₂ hs₁ hs₂
    dsimp only at hp
    rw [hp]
    exact comparison_scalar_difference_core T hT b hs₁ hs₂ hσ
  · intro s hs
    have hd := (comparison_derivative_formula hP hB hρ hnorm hskew hσ e he F hF hs).1
    have hp := hpair s s hs hs
    dsimp only at hp
    have hswap : (∫ ω, ⟪HilbertVec.ofVec e + F s ω, HilbertVec.ofVec e + Fstar s ω⟫_ℝ ∂P.toMeasure) =
        ∫ ω, ⟪HilbertVec.ofVec e + Fstar s ω, HilbertVec.ofVec e + F s ω⟫_ℝ ∂P.toMeasure := by
      exact integral_congr_ae (Eventually.of_forall fun ω => real_inner_comm _ _)
    rw [hswap, hp, ← pow_two]
    exact hd

end SpontaneousStochasticity.Gain
