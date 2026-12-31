module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma0Sq
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Cocycle.Flow
import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Forward.Freezing
import MatrixChaos.Composition.Forward.Limit
import MatrixChaos.Composition.Law.Position.Laws
import MatrixChaos.Common.RandomPoint.Freezing
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_apply_zero
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The increments `φ_{0,t'}(y) - φ_{0,t}(y)` of the flow are Gaussian

`sections/07-pf-composition.tex:15-26`: since `φ_{0,t'} = φ_{t,t'} ∘ φ_{0,t}`, the point
`φ_{0,t}(y)` is measurable for `𝓕_t` and `φ_{t,t'}` is independent of `𝓕_t`, freezing at the random
point gives the law `𝒩(0, ½γσ₀²(e^{-2t} - e^{-2t'}) Id)` of the increment (`(e.comp.onepoint)`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- At a fixed point, `φ_{s,t}(x)` is measurable for the band `𝓕_{s,t}`. -/
theorem IsCompFlow.measurable_compSigma (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable[compSigma P W s t] (fun ω => φ s t ω x) := by
  refine measurable_compSigma_of_tendstoInMeasure hW (fun n => ?_) (hφ.measurable s t x)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hφ.tendsto_euler s t hst x).2)
  rw [compEulerFlow_eq_flowEuler _ _ _ _ _ (by positivity)]
  exact ((hW.isFlowDriver_forward hd hQ s t).measurable_flowEuler_band le_rfl
    (fun _ => mem_Icc_of_mem_gridOn hst)).comp (measurable_id.prodMk measurable_const)

/-- **The law of an increment.** For `t ≤ t'` and every `y`, `φ_{0,t'}(y) - φ_{0,t}(y)` has the law
`𝒩(0, ½γσ₀²(e^{-2t} - e^{-2t'}) Id)` (`(e.comp.onepoint)` after freezing at `φ_{0,t}(y)`). -/
theorem IsCompFlow.hasLaw_flow_sub_flow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) {t t' : ℝ≥0}
    (htt : t ≤ t') (y : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω => φ 0 t' ω y - φ 0 t ω y)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
        Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * t) - Real.exp (-2 * t'))) • z) P := by
  set μ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
    Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * t) - Real.exp (-2 * t'))) • z with hμ
  have hc : (fun ω => φ 0 t' ω y - φ 0 t ω y) =ᵐ[P]
      fun ω => φ t t' ω (φ 0 t ω y) - φ 0 t ω y := by
    filter_upwards [hφ.ae_comp hd hQ hW continuous_const] with ω hω
    rw [hω 0 t t' zero_le htt]
    rfl
  refine HasLaw.congr ?_ hc
  have h𝒢 : compSigma P W 0 t ≤ mΩ := backFlow_compSigma_le hW 0 t
  have hY : Measurable[compSigma P W 0 t] (fun ω => φ 0 t ω y) :=
    hφ.measurable_compSigma hd hQ hW zero_le y
  have hAc : ∀ ω, Continuous (φ t t' ω) := fun ω => (hφ.diffeo t t' htt ω).1.continuous
  have hAm : ∀ x, Measurable (fun ω => φ t t' ω x) := hφ.measurable t t'
  have hind : Indep (⨆ x, MeasurableSpace.comap (fun ω => φ t t' ω x) inferInstance)
      (compSigma P W 0 t) P := by
    refine indep_of_indep_of_le_left (hW.indep_compSigma_bands 0 t t') (iSup_le fun x => ?_)
    exact ((hφ.measurable_compSigma hd hQ hW htt x).comap_le)
  have hlaw := fun x => hφ.hasLaw_sub hd hQ hW (IsIsotropicDivFreeCov.apply_zero hd hQ) hγ htt x
  have hAj : Measurable (Function.uncurry fun ω x => φ t t' ω x) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun x ω => φ t t' ω x) hAc hAm).comp
      measurable_swap
  have hmeas : Measurable fun ω => φ t t' ω (φ 0 t ω y) - φ 0 t ω y :=
    (hAj.comp (measurable_id.prodMk (hY.mono h𝒢 le_rfl))).sub (hY.mono h𝒢 le_rfl)
  refine ⟨hmeas.aemeasurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable]
  have hint : Integrable (fun ω => (1 : ℝ) * f (φ t t' ω (φ 0 t ω y) - φ 0 t ω y)) P :=
    Integrable.of_bound ((measurable_const.mul (f.continuous.measurable.comp hmeas)).aestronglyMeasurable)
      ‖f‖ (ae_of_all _ fun ω => by simpa using f.norm_coe_le_norm _)
  have key := integral_mul_comp_randomPoint (P := P) h𝒢 hAc hAm hind hY (H := fun _ => (1 : ℝ))
    measurable_const (h := fun y a => f (a - y))
    (f.continuous.comp (continuous_snd.sub continuous_fst)) hint
  simp only [one_mul] at key
  rw [key]
  have h2 (ω : Ω) : ∫ ω', f (φ t t' ω' (φ 0 t ω y) - φ 0 t ω y) ∂P = ∫ z, f z ∂μ :=
    (hlaw (φ 0 t ω y)).integral_comp (f := f) f.continuous.aestronglyMeasurable
  simp [h2]

end MatrixChaos
