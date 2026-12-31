module

public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Signed.Limit.Estimate
import MatrixChaos.Composition.Signed.Limit.Field
import MatrixChaos.Composition.Signed.Limit.Finite
import MatrixChaos.Composition.Signed.Limit.Kernel
import MatrixChaos.Composition.Signed.Limit.Moments
import MatrixChaos.Composition.Signed.Limit.Random
import MatrixChaos.Frozen.funPairing_compE_eq_neg_integral
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # Proposition 3.4(ii), first sentence: the limit `M^comp` exists

`sections/07-pf-composition.tex:15-26`: the random distribution `⟨Φ, M⟩ = -∫ G_Φ(φ_∞(y), y) dy` is
the `L²` limit of the pairings `⟨Φ, M_t⟩`, by (e.comp.ibp), the Gaussian moments of
`φ_∞(y) - φ_{0,t}(y)` and dominated convergence.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_two_eq {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp

/-- **Proposition 3.4(ii), first sentence.** -/
theorem IsCompFlow.exists_isCompLimit (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) :
    ∃ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P φ M := by
  classical
  obtain ⟨L, hLm, -, hmom⟩ := hφ.exists_flowLimit hd hQ hW hγ
  obtain ⟨K, hK1, hK2⟩ := hmom (2 * d + 4)
  obtain ⟨K', -, hK'⟩ := hφ.exists_lintegral_enorm_pow_le hd hQ hW hγ (2 * d + 4)
  obtain ⟨K₂, hK₂, -⟩ := hmom 2
  set s : ℝ := Real.sqrt (γ * compSigma0Sq Q) with hs
  set B : ℝ≥0∞ := K * ENNReal.ofReal s ^ (2 * d + 4) + K' * ENNReal.ofReal s ^ (2 * d + 4) with hB
  have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)⟩
  set T : ℝ → ℝ≥0∞ := fun R => ENNReal.ofReal ((1 + 2 * R) ^ (2 * d + 4)) + 4 ^ (2 * d + 4) * B with hT
  have hTt : ∀ R, T R ≠ ⊤ := fun R => ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hBt⟩
  have hc : ∀ (t : ℝ≥0) ω, Continuous (φ 0 t ω) := fun t ω => (hφ.diffeo 0 t zero_le ω).1.continuous
  have hXm : ∀ t : ℝ≥0, Measurable (Function.uncurry fun ω y => φ 0 t ω y) := fun t =>
    (measurable_uncurry_of_continuous_of_measurable (u := fun y ω => φ 0 t ω y) (hc t)
      (hφ.measurable 0 t)).comp measurable_swap
  have hLy : ∀ y, Measurable fun ω => L ω y := fun y => hLm.comp (measurable_id.prodMk measurable_const)
  have hTL : ∀ R : ℝ, 1 ≤ R → ∀ y, P {ω | ‖L ω y‖ ≤ R} ≤
      T R * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ))) := fun R hR y =>
    measure_norm_le_le_weight (2 * d + 4) (X := fun ω => L ω y) ((hLy y).sub_const y).aemeasurable
      ((hK2 y).trans le_self_add) hR
  have hTX : ∀ (R : ℝ), 1 ≤ R → ∀ (t : ℝ≥0) y, P {ω | ‖φ 0 t ω y‖ ≤ R} ≤
      T R * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ))) := fun R hR t y =>
    measure_norm_le_le_weight (2 * d + 4) (X := fun ω => φ 0 t ω y)
      (((hXm t).comp (measurable_id.prodMk measurable_const)).sub_const y).aemeasurable
      ((hK' t y).trans le_add_self) hR
  have hI : ∀ n : ℕ, ∀ᵐ ω ∂P, ∫⁻ y in {y | ‖L ω y‖ ≤ n}, ‖y‖ₑ ≠ ⊤ := fun n => by
    filter_upwards [ae_lintegral_norm_le_lt_top (P := P) hLm (hT := hTt (max (n : ℝ) 1))
      (hTL _ (le_max_right _ _))] with ω hω
    exact ((lintegral_mono_set (fun y (hy : ‖L ω y‖ ≤ n) => (hy.trans (le_max_left _ _) :
      ‖L ω y‖ ≤ max (n : ℝ) 1))).trans_lt hω).ne
  obtain ⟨M, hRM, hM⟩ := exists_randomDistribution_comp hLm hI
  refine ⟨M, hRM, fun Φ => ?_⟩
  obtain ⟨R, Λ, hR1, hΛ, hG0, hGb, hGL⟩ := exists_compLimitKernel_bounds Φ
  have hGm : Measurable (Function.uncurry (compLimitKernel Φ)) :=
    (continuous_compLimitKernel Φ).measurable
  have hLint := lintegral_enorm_sq_integral_kernel_lt_top (P := P) hΛ hGm hG0 hGb hLm (hTt R)
    (hTL R hR1)
  have hae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, funPairing (testMatrix Φ) (compE φ 0 t ω) - matPairing Φ (M ω) =
      -∫ y, (compLimitKernel Φ (φ 0 t ω y) y - compLimitKernel Φ (L ω y) y) := fun t => by
    filter_upwards [funPairing_compE_eq_neg_integral hd hQ hW hγ hφ, hM,
      ae_lintegral_norm_le_lt_top (P := P) (hXm t) (hTt R) (hTX R hR1 t)] with ω h1 h2 h3
    have h1' : funPairing (testMatrix Φ) (compE φ 0 t ω) =
        -∫ y, compLimitKernel Φ (φ 0 t ω y) y := h1.1 t Φ
    have hi : Integrable fun y => compLimitKernel Φ (φ 0 t ω y) y :=
      integrable_comp_of_lintegral_lt_top hGm hG0 hGb (hXm t).of_uncurry_left h3
    rw [h1', (h2 Φ).2, integral_sub hi (h2 Φ).1, neg_sub_neg, neg_sub]
  have hDm : ∀ t : ℝ≥0, Measurable fun ω => ∫ y, (compLimitKernel Φ (φ 0 t ω y) y -
      compLimitKernel Φ (L ω y) y) := fun t =>
    (StronglyMeasurable.integral_prod_right' (f := fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      compLimitKernel Φ (φ 0 t p.1 p.2) p.2 - compLimitKernel Φ (L p.1 p.2) p.2)
      ((hGm.comp ((hXm t).prodMk measurable_snd)).sub
        (hGm.comp (hLm.prodMk measurable_snd))).stronglyMeasurable).measurable
  have hnorm : ∀ t : ℝ≥0, eLpNorm (fun ω => funPairing (testMatrix Φ) (compE φ 0 t ω) -
      matPairing Φ (M ω)) 2 P = (∫⁻ ω, ‖∫ y, (compLimitKernel Φ (φ 0 t ω y) y -
        compLimitKernel Φ (L ω y) y)‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := fun t => by
    have hm : AEStronglyMeasurable (fun ω => -∫ y, (compLimitKernel Φ (φ 0 t ω y) y -
        compLimitKernel Φ (L ω y) y)) P := (hDm t).neg.aestronglyMeasurable
    rw [eLpNorm_congr_ae ((hae t).mono fun ω h => h), eLpNorm_two_eq hm]
    simp only [enorm_neg]
  have hLm' : Measurable fun ω => ∫ y, compLimitKernel Φ (L ω y) y :=
    (StronglyMeasurable.integral_prod_right' (f := fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      compLimitKernel Φ (L p.1 p.2) p.2) (hGm.comp (hLm.prodMk measurable_snd)).stronglyMeasurable).measurable
  refine ⟨?_, ?_⟩
  · have h := eLpNorm_congr_ae (p := 2) (μ := P) (hM.mono fun ω h => (h Φ).2)
    have hm : AEStronglyMeasurable (fun ω => -∫ y, compLimitKernel Φ (L ω y) y) P :=
      hLm'.neg.aestronglyMeasurable
    rw [memLp_iff, h, eLpNorm_two_eq hm]
    simp only [enorm_neg]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hLint.ne
  · simp only [hnorm]
    have hΔ : ∀ y, Tendsto (fun t : ℝ≥0 => ∫⁻ ω, ‖φ 0 t ω y - L ω y‖ₑ ^ 2 ∂P) atTop (𝓝 0) := fun y => by
      have h0 : Tendsto (fun t : ℝ≥0 => (K₂ : ℝ≥0∞) * ENNReal.ofReal (s * Real.exp (-t)) ^ 2) atTop
          (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ≥0 => s * Real.exp (-(t : ℝ))) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_mul s
        have h2 := ((ENNReal.continuous_pow 2).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto 0).comp h1)
        simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun t => bot_le)
        (fun t => ?_)
      simpa only [enorm_sub_rev (φ 0 t _ y)] using hK₂ t y
    have key := tendsto_lintegral_enorm_sq_integral_kernel_sub (P := P) hΛ hGm hG0 hGb hGL hXm hLm
      (hTt R) (hTX R hR1) (hTL R hR1) hΔ
    have h := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp key
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    exact h

end MatrixChaos
