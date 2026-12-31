module

public import SpontaneousStochasticity.Gain.Derivative
import SpontaneousStochasticity.Gain.ActiveVarianceInterface
import SpontaneousStochasticity.Gain.ClippingTail
import SpontaneousStochasticity.Gain.NormalizedIntervals
import SpontaneousStochasticity.Gain.RelativeTruncation
import SpontaneousStochasticity.Gain.ScalarBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The uniform logarithmic-derivative gain -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Interfaces
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

private theorem comparison_reference_values (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {σ : ℝ} (hσ : 0 < σ) (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    (F : ℝ → ComparisonL2 P) (hF : Gain.isComparisonGradientFamily P σ B e false F) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let T := comparisonCompression M
    let b := comparisonForcing M e
    let S := fun s => Gain.clippedEffectiveDiffusivity P σ B e s (F s)
    S σ / σ = 1 + ⟪b, comparisonResolvent T 1 b⟫_ℝ ∧
      deriv S σ = 1 - ⟪b, (comparisonResolvent T 1 ^ 2) b⟫_ℝ := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let T := comparisonCompression M
  let b := comparisonForcing M e
  let S := fun s => Gain.clippedEffectiveDiffusivity P σ B e s (F s)
  have hf : S σ = σ + σ * ⟪b, comparisonResolvent T (σ / σ) b⟫_ℝ :=
    comparison_scalar_formula hP hB hρ hbound hskew hσ hσ e he (F σ) (hF σ hσ)
  have hd : deriv S σ = 1 - ⟪b, (comparisonResolvent T (σ / σ) ^ 2) b⟫_ℝ :=
    (comparison_derivative_formula hP hB hρ hbound hskew hσ e he F hF hσ).1.deriv
  change S σ / σ = _ ∧ deriv S σ = _
  constructor
  · rw [hf, div_self hσ.ne', add_div, div_self hσ.ne', mul_comm σ, mul_div_cancel_right₀ _ hσ.ne']
  · simpa only [div_self hσ.ne'] using hd

/-- The bounds of sections/04-fixed-cutoff.tex:827 on the actual normalized
comparison diffusivity and its viscosity derivative. -/
theorem comparison_reference_intervals (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1 / 10)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {σ : ℝ} (hσ : 0 < σ) (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    (F : ℝ → ComparisonL2 P) (hF : Gain.isComparisonGradientFamily P σ B e false F) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let μtr := ‖comparisonForcing M e‖ ^ 2
    let S := fun s => Gain.clippedEffectiveDiffusivity P σ B e s (F s)
    (1 + μtr / (101 / 100) ≤ S σ / σ ∧ S σ / σ ≤ 1 + μtr) ∧
      (1 - μtr ≤ deriv S σ ∧ deriv S σ ≤ 1 - (97 / 100) * μtr) := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let T := comparisonCompression M
  let b := comparisonForcing M e
  let S := fun s => Gain.clippedEffectiveDiffusivity P σ B e s (F s)
  have hT : star T = -T :=
    comparisonCompression_skew hB hρ hbound (comparison_matrix_skew hskew)
  have hTnorm : ‖T‖ ≤ 1 / 10 :=
    (norm_comparisonCompression_le M).trans
      ((norm_comparisonBoundedMultiplier_le (μ := P.toMeasure) hB hρ hbound).trans hr)
  obtain ⟨hS, hD⟩ := comparison_reference_values hP hB hρ hbound hskew hσ e he F hF
  change (_ ≤ S σ / σ ∧ S σ / σ ≤ _) ∧ (_ ≤ deriv S σ ∧ deriv S σ ≤ _)
  rw [hS, hD]
  obtain ⟨hl, hu⟩ := comparison_reference_diffusivity_bounds T hT hTnorm b
  obtain ⟨hdl, hdu⟩ := comparison_reference_derivative_bounds T hT hTnorm b
  exact ⟨⟨add_le_add_right hl _, add_le_add_right hu _⟩, ⟨sub_le_sub_left hdu _, sub_le_sub_left hdl _⟩⟩

/-- The active-scale variance and both gain intervals use the same threshold.
The derivative ratio is strictly between zero and one. Conditional on `p.comparison.field`
(properties), `e.comparison.tail`, and `p.comparison.field` (variance). -/
theorem comparison_activeGain_cond
    (h_properties : Compare.comparisonFieldPropertiesStmt)
    (h_tail : Compare.comparisonTailStmt)
    (h_variance : Compare.comparisonFieldVarianceStmt) :
    ∀ ψ, Compare.IsComparisonBump ψ →
    ∀ (d : ℕ) (hd : 2 ≤ d) (cstar c1 : ℝ), 0 < cstar → 0 < c1 → c1 ≤ 1 →
      ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
        Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
        let h := Blocks.blockWidth c1 gamma
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let μ := Compare.comparisonVariance gamma cstar σ m h h0
        let W := c1 * Real.log 3 * Real.sqrt gamma
        let Btr := Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0)
        W / 2 ≤ μ ∧ μ ≤ 2 * W ∧
        ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
        ∀ F, Gain.isComparisonGradientFamily P σ Btr e false F →
          let S := fun s => Gain.clippedEffectiveDiffusivity P σ Btr e s (F s)
          S σ / σ ∈ Set.Icc (1 + (47 / 50) * μ) (1 + (21 / 20) * μ) ∧
          σ * deriv S σ / S σ ∈ Set.Icc (1 - (21 / 10) * μ) (1 - (21 / 16) * μ) ∧
          0 < σ * deriv S σ / S σ ∧ σ * deriv S σ / S σ < 1 := by
  intro ψ hψ d hd cstar c1 hcstar hc1 hc1le
  obtain ⟨_, _, hactive⟩ := comparisonGainActiveVarianceStmt_cond d cstar hd hcstar
  obtain ⟨δv, hδv, hδvle, hvar⟩ := hactive c1 hc1 hc1le
  obtain ⟨C, c, δt, hC, hc, hδt, _, htail⟩ :=
    comparison_projected_clipping_tail_cond h_tail h_variance d cstar hd hcstar
  let k := c1 * Real.log 3 / 2
  have hk : 0 < k := div_pos (mul_pos hc1 (Real.log_pos (by norm_num))) two_pos
  obtain ⟨δr, hδr, _, hrel⟩ :=
    comparison_relative_truncation_threshold (div_pos hc hc1) hk hC
  refine ⟨min δv (min δt δr), lt_min hδv (lt_min hδt hδr),
    (min_le_left _ _).trans hδvle, ?_⟩
  intro gamma hg hγ P hP ν m h0 hact
  dsimp only
  let h := Blocks.blockWidth c1 gamma
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let B := Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0)
  let μ := Compare.comparisonVariance gamma cstar σ m h h0
  have hblock : Compare.IsComparisonBlock gamma c1 h0 := by
    obtain ⟨_, hc, hcl, hh, hh0, hhcut⟩ := hact
    exact ⟨hg, hγ.trans ((min_le_left _ _).trans hδvle), hc, hcl, hh, hh0, hhcut⟩
  obtain ⟨hB, hskew, hnorm, hρ, hr⟩ :=
    comparison_clipped_operator_data_cond h_properties P hP ν m h0 hblock hd hψ
  let M := comparisonMultiplication (P := P) hB hρ hnorm
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨_, _, _, _, _, _, _, _, hl, hh, hu⟩ :=
    hvar gamma hg (hγ.trans (min_le_left _ _)) P hP ν m h0 hact
  have hμ : k * Real.sqrt gamma ≤ μ := by
    change c1 * Real.log 3 / 2 * Real.sqrt gamma ≤ μ
    rw [div_mul_eq_mul_div]
    exact hl
  have hμpos : 0 < μ := (mul_pos hk (Real.sqrt_pos.2 hg)).trans_le hμ
  have hu' : μ ≤ 1 / 50 := hu
  refine ⟨hl, hh, ?_⟩
  intro e he F hF
  let S := fun s => Gain.clippedEffectiveDiffusivity P σ B e s (F s)
  let μtr := ‖comparisonForcing M e‖ ^ 2
  have ht := htail gamma c1 hg (hγ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    P hP ν m h0 hblock ψ hψ hB hρ hnorm e he
  have hr' := hrel gamma hg (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) μ hμ
  rw [neg_div, div_div] at hr'
  rw [← neg_div] at hr'
  have htr : |μtr - μ| ≤ μ / 20 :=
    comparison_variance_error_of_sqrt_error hμpos.le (sq_nonneg _) (ht.trans hr')
  obtain ⟨hS, hD⟩ := comparison_reference_intervals hP hB hρ hr hnorm hskew hσ e he F hF
  obtain ⟨hSl, hSu, hDl, hDu⟩ := comparison_absolute_bounds hμpos.le htr hS hD
  have hlog := comparison_log_derivative_bounds hμpos.le hu' hSl hSu hDl hDu
  change S σ / σ ∈ _ ∧ σ * deriv S σ / S σ ∈ _ ∧
    0 < σ * deriv S σ / S σ ∧ σ * deriv S σ / S σ < 1
  refine ⟨⟨hSl, hSu⟩, ?_⟩
  have heq : σ * deriv S σ / S σ = deriv S σ / (S σ / σ) := by
    rw [div_div_eq_mul_div, mul_comm]
  rw [heq]
  exact ⟨hlog, (show 0 < 1 - (21 / 10) * μ by linarith only [hu']).trans_le hlog.1,
    hlog.2.trans_lt (by linarith only [hμpos])⟩

/-- The two comparison contraction intervals. Conditional on `p.comparison.field` (properties),
`e.comparison.tail`, and `p.comparison.field` (variance). -/
theorem comparisonContractionStmt_cond
    (h_properties : Compare.comparisonFieldPropertiesStmt)
    (h_tail : Compare.comparisonTailStmt)
    (h_variance : Compare.comparisonFieldVarianceStmt) :
    Gain.comparisonContractionStmt := by
  intro ψ hψ d hd cstar c1 hcstar hc1 hc1le
  obtain ⟨δ, hδ, hδle, h⟩ :=
    comparison_activeGain_cond h_properties h_tail h_variance ψ hψ d hd cstar c1 hcstar hc1 hc1le
  refine ⟨δ, hδ, hδle, ?_⟩
  intro gamma hg hγ P hP ν m h0 hact
  dsimp only
  intro e he F hF
  obtain ⟨hS, hD, _, _⟩ := (h gamma hg hγ P hP ν m h0 hact).2.2 e he F hF
  exact ⟨hS, hD⟩

end SpontaneousStochasticity.Gain
