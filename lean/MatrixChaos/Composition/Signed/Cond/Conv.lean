module

public import MatrixChaos.Composition.Signed.Cond.Smoothing
import MatrixChaos.Composition.Signed.Cond.Ibp
import MatrixChaos.Composition.Signed.Cond.Tail
import MatrixChaos.Composition.Signed.Cond.Weighted
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # `L¹(P)` convergence of `∫ Y_s(y)_j (𝖯_{σ_t} h)(y) dy` as `t → ∞`

`sections/07-pf-composition.tex:28`: dominated convergence on the right-hand side of the conditional
expectation, using `|𝖯_σ h| ≤ ‖h‖_∞ ϑ` (`(e.pf.comp.tail)`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Dominated convergence.** For `h` continuous with compact support,
`∫ Y_s(y)_j (𝖯_{σ_t} h)(y) dy → ∫ Y_s(y)_j (𝖯_τ h)(y) dy` in `L¹(P)`, where `τ = ½γσ₀²e^{-2s}`. -/
theorem tendsto_eLpNorm_integral_compInvFlow_gaussSmooth (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0) (j : Fin d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Tendsto (fun t : ℝ≥0 => eLpNorm
      ((fun ω => ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth h (condSigma Q γ s t) y) -
        fun ω => ∫ y, compInvFlow φ 0 s ω y j *
          gaussSmooth h (Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * s))) y) 1 P)
      atTop (𝓝 0) := by
  obtain ⟨B, R, hB, hR⟩ := exists_bound_of_hasCompactSupport hc hs
  set σ₀ := Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * (s : ℝ)))
  obtain ⟨a, ha, hL1⟩ := exists_eLpNorm_integral_compInvFlow_mul_le hd hQ hW hγ hφ s j
  obtain ⟨C, hC⟩ := exists_integral_norm_comp_gaussian_le hc hB hR
    (σ' := Real.sqrt |1 / 2 * γ * compSigma0Sq Q|)
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl (Real.sqrt_nonneg _) 0
    have h0 : 0 ≤ ∫ z, ‖h (0 + (0 : ℝ) • z)‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      integral_nonneg fun _ => norm_nonneg _
    simpa using h0.trans this
  have hσ₀ : σ₀ ≤ Real.sqrt |1 / 2 * γ * compSigma0Sq Q| := sqrt_le_sqrt_abs _ s
  have hb (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ Real.sqrt |1 / 2 * γ * compSigma0Sq Q|) (y) :
      ‖gaussSmooth h σ y‖ ≤ C * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := norm_gaussSmooth_le hC h0 h1 y
  have hbd (t : ℝ≥0) (ht : s ≤ t) (y) : ‖gaussSmooth h (condSigma Q γ s t) y - gaussSmooth h σ₀ y‖ ≤
      2 * C * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := by
    refine (norm_sub_le _ _).trans ?_
    have h1 := hb (condSigma Q γ s t) (Real.sqrt_nonneg _) (condSigma_le Q γ ht) y
    have h2 := hb σ₀ (Real.sqrt_nonneg _) hσ₀ y
    linarith
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      2 * C * ((a + ‖y‖) * (1 + ‖y‖) ^ (-((d : ℝ) + 2)))) := by
    refine integrable_of_norm_le_tail (a := a) (C := 2 * C) ?_ (by linarith) fun y => ?_
    · exact (measurable_const.mul ((measurable_const.add measurable_norm).mul
        ((measurable_const.add measurable_norm).pow_const _))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖) (-((d : ℝ) + 2)); positivity)]
  have hm (σ : ℝ) : Measurable (gaussSmooth h σ) := measurable_gaussSmooth hc σ
  have hae : ∀ t : ℝ≥0, s ≤ t →
      ((fun ω => ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth h (condSigma Q γ s t) y) -
        fun ω => ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth h σ₀ y) =ᵐ[P]
      fun ω => ∫ y, compInvFlow φ 0 s ω y j *
        (gaussSmooth h (condSigma Q γ s t) y - gaussSmooth h σ₀ y) := by
    intro t ht
    filter_upwards [ae_integrable_compInvFlow_mul hd hQ hW hγ hφ s j (hm (condSigma Q γ s t)) hC0
        (hb (condSigma Q γ s t) (Real.sqrt_nonneg _) (condSigma_le Q γ ht)),
      ae_integrable_compInvFlow_mul hd hQ hW hγ hφ s j (hm σ₀) hC0
        (hb σ₀ (Real.sqrt_nonneg _) hσ₀)] with ω h1 h2
    simp only [Pi.sub_apply, mul_sub]
    exact (integral_sub h1 h2).symm
  have hup : Tendsto (fun t : ℝ≥0 => ∫⁻ y, ENNReal.ofReal
      (‖gaussSmooth h (condSigma Q γ s t) y - gaussSmooth h σ₀ y‖ * (a + ‖y‖))) atTop (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (l := atTop)
      (F := fun (t : ℝ≥0) y => ENNReal.ofReal
        (‖gaussSmooth h (condSigma Q γ s t) y - gaussSmooth h σ₀ y‖ * (a + ‖y‖)))
      (f := fun _ => 0)
      (fun y => ENNReal.ofReal (2 * C * ((a + ‖y‖) * (1 + ‖y‖) ^ (-((d : ℝ) + 2)))))
      (Eventually.of_forall fun t => ENNReal.measurable_ofReal.comp
        (((hm _).sub (hm _)).norm.mul (measurable_const.add measurable_norm)))
      (by
        filter_upwards [eventually_ge_atTop s] with t ht
        refine ae_of_all _ fun y => ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ (2 * C * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) * (a + ‖y‖) :=
              mul_le_mul_of_nonneg_right (hbd t ht y) (by positivity)
          _ = _ := by ring)
      hint.lintegral_lt_top.ne
      (ae_of_all _ fun y => by
        have h1 := ((tendsto_gaussSmooth hc hB (tendsto_condSigma Q γ s) y).sub_const
          (gaussSmooth h σ₀ y)).norm.mul_const (a + ‖y‖)
        rw [sub_self, norm_zero, zero_mul] at h1
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [eLpNorm_congr_ae (hae t ht)]
  exact hL1 ((hm _).sub (hm _))

end MatrixChaos
