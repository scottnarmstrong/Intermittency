module

public import MatrixChaos.Composition.Signed.Cond.Moments
import MatrixChaos.Composition.Signed.Cond.Tail
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The Gaussian smoothing `𝖯_σ h` and its limit as `t → ∞`

`sections/07-pf-composition.tex:28`: `(𝖯_σ h)(y) = E[h(y + σZ)]`, `σ_t² = ½γσ₀²(e^{-2s} - e^{-2t}) → τ =
½γσ₀²e^{-2s}`; for bounded continuous `h` the smoothings converge pointwise and are dominated by the tail
bound of `h`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The Gaussian smoothing `(𝖯_σ h)(y) = ∫ h(y + σ z) dz`, `z` standard Gaussian. -/
@[expose] noncomputable def gaussSmooth (h : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, h (y + σ • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The smoothing of a continuous function is measurable. -/
theorem measurable_gaussSmooth {h : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous h) (σ : ℝ) :
    Measurable (gaussSmooth h σ) := by
  have : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      h (p.1 + σ • p.2)) :=
    hc.measurable.comp (measurable_fst.add (measurable_snd.const_smul σ))
  exact (this.stronglyMeasurable.integral_prod_right'
    (ν := stdGaussian (EuclideanSpace ℝ (Fin d)))).measurable

/-- The smoothing of a function with the tail bound `C (1+|y|)^{-(d+2)}`. -/
theorem norm_gaussSmooth_le {h : EuclideanSpace ℝ (Fin d) → ℝ} {C σ σ' : ℝ}
    (hC : ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ' → ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ z, ‖h (y + σ • z)‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        C * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) (h0 : 0 ≤ σ) (h1 : σ ≤ σ')
    (y : EuclideanSpace ℝ (Fin d)) : ‖gaussSmooth h σ y‖ ≤ C * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) :=
  (norm_integral_le_integral_norm _).trans (hC σ h0 h1 y)

/-- Continuous bounded `h`: `𝖯_{σ_n} h (y) → 𝖯_σ h (y)` as `σ_n → σ`. -/
theorem tendsto_gaussSmooth {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B)
    {σs : ι → ℝ} {σ : ℝ} (hσ : Tendsto σs l (𝓝 σ)) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t => gaussSmooth h (σs t) y) l (𝓝 (gaussSmooth h σ y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun t =>
      (hc.measurable.comp (measurable_const.add (measurable_id.const_smul (σs t)))).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun z => hB _
  · exact ae_of_all _ fun z => (hc.tendsto _).comp (tendsto_const_nhds.add (hσ.smul_const z))

/-- `σ_t = condSigma Q γ s t → (½γσ₀²e^{-2s})^{1/2}` as `t → ∞`. -/
theorem tendsto_condSigma (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (γ : ℝ)
    (s : ℝ≥0) : Tendsto (fun t : ℝ≥0 => condSigma Q γ s t) atTop
      (𝓝 (Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * s)))) := by
  have h1 : Tendsto (fun t : ℝ≥0 => Real.exp (-2 * (t : ℝ))) atTop (𝓝 0) := by
    exact (Real.tendsto_exp_atBot).comp
      ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).comp
        (NNReal.tendsto_coe_atTop.2 tendsto_id))
  have h2 := (tendsto_const_nhds (x := 1 / 2 * γ * compSigma0Sq Q)).mul
    ((tendsto_const_nhds (x := Real.exp (-2 * (s : ℝ)))).sub h1)
  have h3 := (Real.continuous_sqrt.tendsto _).comp h2
  simpa [condSigma, Function.comp_def] using h3

/-- `0 ≤ σ_t ≤ (½|γ|σ₀²)^{1/2}` for `t ≥ s`, and the same for the limit. -/
theorem condSigma_le (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) : condSigma Q γ s t ≤ Real.sqrt |1 / 2 * γ * compSigma0Sq Q| := by
  refine Real.sqrt_le_sqrt ?_
  have h1 : Real.exp (-2 * (t : ℝ)) ≤ Real.exp (-2 * (s : ℝ)) :=
    Real.exp_le_exp.2 (by have : (s : ℝ) ≤ t := hst; linarith)
  have h2 : Real.exp (-2 * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [NNReal.coe_nonneg s])
  have h3 : 0 < Real.exp (-2 * (t : ℝ)) := Real.exp_pos _
  calc _ ≤ |1 / 2 * γ * compSigma0Sq Q| * (Real.exp (-2 * (s : ℝ)) - Real.exp (-2 * (t : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    _ ≤ |1 / 2 * γ * compSigma0Sq Q| * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := mul_one _

/-- The limit also satisfies the bound. -/
theorem sqrt_le_sqrt_abs (c : ℝ) (s : ℝ≥0) :
    Real.sqrt (c * Real.exp (-2 * (s : ℝ))) ≤ Real.sqrt |c| :=
  Real.sqrt_le_sqrt (by
    have h2 : Real.exp (-2 * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [NNReal.coe_nonneg s])
    calc c * _ ≤ |c| * Real.exp (-2 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |c| := mul_one _)

end MatrixChaos
