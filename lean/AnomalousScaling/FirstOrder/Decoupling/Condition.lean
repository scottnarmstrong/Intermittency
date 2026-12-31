module

public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.FirstOrder.Decoupling.Resample
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Root.Defs.ShellSigma
import AnomalousScaling.SecondOrder.Slopes.Data
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioning on the shells of scales at most `l`

The conditional expectations given `𝓕_{≤l}` of AZ Theorem `t.decoupling`
(`sections/13-first-order.tex:527`) are the averages over an independent sample of the shells of
scales above `l`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root (completedSigma completedLaw)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `σ(j_k : k ≤ l) ≤ 𝓕_{≤l}`. -/
private theorem dec_shellsSigma_le_sigmaLE (M : ABKModel d) (l : ℤ) :
    shellsSigma d (Set.Iic l) ≤ sigmaLE M l Set.univ := by
  refine iSup₂_le fun k hk ↦ le_sup_of_le_left ?_
  refine le_iSup₂_of_le k (Set.mem_Iic.1 hk) ?_
  refine (MeasurableSpace.comap_mono
    AnomalousScaling.Root.shellMeasurableSpace_le_iSup_comap_eval).trans ?_
  rw [MeasurableSpace.comap_iSup]
  exact iSup_mono fun x ↦ le_iSup_of_le (Set.mem_univ x) MeasurableSpace.comap_comp.le

/-- Averaging over the other shells does not change the integrals over the events of
`𝓕_{≤l}`. -/
private theorem dec_ae_mem (M : ABKModel d) (l : ℤ) {s : Set (ℤ → ShellField d)}
    (hs : MeasurableSet[sigmaLE M l Set.univ] s) :
    ∀ᵐ x ∂M.P.toMeasure.prod M.P.toMeasure,
      (decMerge (Set.Iic l)ᶜ x ∈ s) = (x.1 ∈ s) := by
  have hs' : MeasurableSet[completion M.P.toMeasure (shellsSigma d (Set.Iic l))] s :=
    AnomalousScaling.Block.blk_sigmaLE_le_shellSigma M l Set.univ s hs
  let : MeasurableSpace (ℤ → ShellField d) :=
    completion M.P.toMeasure (shellsSigma d (Set.Iic l))
  exact ae_comp_decMerge_eq M (Set.Iic l) (f := fun ω ↦ ω ∈ s) (measurableSet_setOfPred.1 hs')

/-- The conditional expectation given `𝓕_{≤l}` of a nonnegative measurable function. -/
theorem dec_condLExp (M : ABKModel d) (l : ℤ) {H : (ℤ → ShellField d) → ℝ≥0∞}
    (hH : Measurable H) :
    (completedLaw M)⁻[H | sigmaLE M l Set.univ] =ᵐ[M.P.toMeasure]
      fun ω ↦ ∫⁻ ω', H (decMerge (Set.Iic l)ᶜ (ω, ω')) ∂M.P.toMeasure := by
  set G : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ ∫⁻ ω', H (decMerge (Set.Iic l)ᶜ (ω, ω')) ∂M.P.toMeasure with hG
  have hGm : Measurable[sigmaLE M l Set.univ] G :=
    (@Measurable.lintegral_prod_right' _ _ (shellsSigma d (Set.Iic l)) MeasurableSpace.pi
      M.P.toMeasure _ _ (hH.comp (measurable_decMerge_prod (Set.Iic l)))).mono
      (dec_shellsSigma_le_sigmaLE M l) le_rfl
  have hGpi : Measurable G :=
    (@Measurable.lintegral_prod_right' _ _ (shellsSigma d (Set.Iic l)) MeasurableSpace.pi
      M.P.toMeasure _ _ (hH.comp (measurable_decMerge_prod (Set.Iic l)))).mono
      (shellsSigma_le_pi _) le_rfl
  have h : G =ᵐ[completedLaw M] (completedLaw M)⁻[H | sigmaLE M l Set.univ] := by
    refine ae_eq_condLExp (AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _) _ _ hGm fun s hs ↦ ?_
    have hsc : MeasurableSet[completedSigma M] s := AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _ s hs
    have hsn : NullMeasurableSet s M.P.toMeasure := hsc
    rw [← lintegral_indicator hsc, ← lintegral_indicator hsc,
      AnomalousScaling.SecondOrder.so_lintegral_completedLaw M (hGpi.aemeasurable.indicator₀ hsn),
      AnomalousScaling.SecondOrder.so_lintegral_completedLaw M (hH.aemeasurable.indicator₀ hsn)]
    have hm := measurePreserving_decMerge M (Set.Iic l)ᶜ
    have hind : AEMeasurable (s.indicator H) M.P.toMeasure := hH.aemeasurable.indicator₀ hsn
    conv_rhs => rw [← hm.map_eq]
    rw [lintegral_map' (by rwa [hm.map_eq]) hm.measurable.aemeasurable,
      lintegral_prod (fun x ↦ s.indicator H (decMerge (Set.Iic l)ᶜ x))
        (hind.comp_quasiMeasurePreserving hm.quasiMeasurePreserving)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (dec_ae_mem M l hs)] with ω hω
    have e : ∫⁻ ω', s.indicator H (decMerge (Set.Iic l)ᶜ (ω, ω')) ∂M.P.toMeasure =
        ∫⁻ ω', s.indicator (fun _ ↦ H (decMerge (Set.Iic l)ᶜ (ω, ω'))) ω ∂M.P.toMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [hω] with ω' hω'
      by_cases h : ω ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hω'.symm ▸ h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (hω'.symm ▸ h)]
    rw [e]
    by_cases h : ω ∈ s <;> simp [h, hG]
  exact ae_iff.2 (ae_iff.1 h.symm)

/-- The conditional expectation given `𝓕_{≤l}` of an integrable function with the measurable
version `f₀`. -/
theorem dec_condExp (M : ABKModel d) (l : ℤ) {f f₀ : (ℤ → ShellField d) → ℝ}
    (hf₀ : StronglyMeasurable f₀) (hf : Integrable f₀ M.P.toMeasure)
    (hff : f =ᵐ[M.P.toMeasure] f₀) :
    (completedLaw M)[f | sigmaLE M l Set.univ] =ᵐ[M.P.toMeasure]
      fun ω ↦ ∫ ω', f₀ (decMerge (Set.Iic l)ᶜ (ω, ω')) ∂M.P.toMeasure := by
  set G : (ℤ → ShellField d) → ℝ :=
    fun ω ↦ ∫ ω', f₀ (decMerge (Set.Iic l)ᶜ (ω, ω')) ∂M.P.toMeasure with hG
  have hm := measurePreserving_decMerge M (Set.Iic l)ᶜ
  have hGS := stronglyMeasurable_integral_decMerge M (Set.Iic l) hf₀
  have hGm : StronglyMeasurable[sigmaLE M l Set.univ] G :=
    hGS.mono (dec_shellsSigma_le_sigmaLE M l)
  have hGpi : StronglyMeasurable G := hGS.mono (shellsSigma_le_pi _)
  have htrim : (completedLaw M).trim (AnomalousScaling.Root.pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun s hs ↦ by
      rw [trim_measurableSet_eq _ hs]
      rfl
  have hcomp : ∀ u : (ℤ → ShellField d) → ℝ, StronglyMeasurable u → Integrable u M.P.toMeasure →
      Integrable u (completedLaw M) := fun u hu hui ↦
    integrable_of_integrable_trim (AnomalousScaling.Root.pi_le_completedSigma M) (by rwa [htrim])
  have hGi : Integrable G M.P.toMeasure :=
    (hm.integrable_comp_of_integrable hf).integral_prod_left
  have hfc : f =ᵐ[completedLaw M] f₀ := AnomalousScaling.SecondOrder.so_ae_completedLaw M hff
  have h : G =ᵐ[completedLaw M] (completedLaw M)[f | sigmaLE M l Set.univ] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _)
      ((hcomp f₀ hf₀ hf).congr hfc.symm) (fun s _ _ ↦ (hcomp G hGpi hGi).integrableOn)
      (fun s hs _ ↦ ?_) hGm.aestronglyMeasurable
    have hsc : MeasurableSet[completedSigma M] s := AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _ s hs
    have hsn : NullMeasurableSet s M.P.toMeasure := hsc
    have hval : ∀ u : (ℤ → ShellField d) → ℝ, StronglyMeasurable u →
        Integrable u M.P.toMeasure →
        ∫ ω in s, u ω ∂completedLaw M = ∫ ω, s.indicator u ω ∂M.P.toMeasure := by
      intro u hu hui
      have hae : s =ᵐ[M.P.toMeasure] toMeasurable M.P.toMeasure s :=
        hsn.toMeasurable_ae_eq.symm
      have ht : MeasurableSet (toMeasurable M.P.toMeasure s) := measurableSet_toMeasurable _ _
      rw [setIntegral_congr_set (show s =ᵐ[completedLaw M] toMeasurable M.P.toMeasure s from
          AnomalousScaling.SecondOrder.so_ae_completedLaw M hae),
        integral_congr_ae (indicator_ae_eq_of_ae_eq_set hae), integral_indicator ht]
      conv_rhs => rw [← htrim]
      rw [setIntegral_trim (AnomalousScaling.Root.pi_le_completedSigma M) hu ht, htrim]
    rw [setIntegral_congr_ae hsc (hfc.mono fun ω hω _ ↦ hω), hval G hGpi hGi, hval f₀ hf₀ hf]
    have hind : Integrable (s.indicator f₀) M.P.toMeasure := hf.indicator₀ hsn
    conv_rhs => rw [← hm.map_eq]
    rw [integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hind.1),
      integral_prod (fun x ↦ s.indicator f₀ (decMerge (Set.Iic l)ᶜ x))
        (hm.integrable_comp_of_integrable hind)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (dec_ae_mem M l hs)] with ω hω
    have e : ∫ ω', s.indicator f₀ (decMerge (Set.Iic l)ᶜ (ω, ω')) ∂M.P.toMeasure =
        ∫ ω', s.indicator (fun _ ↦ f₀ (decMerge (Set.Iic l)ᶜ (ω, ω'))) ω ∂M.P.toMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hω] with ω' hω'
      by_cases h : ω ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hω'.symm ▸ h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (hω'.symm ▸ h)]
    rw [e]
    by_cases h : ω ∈ s <;> simp [h, hG]
  exact ae_iff.2 (ae_iff.1 h.symm)

/-- A function which is measurable for the completion of `σ(j_k : k ∈ S)` agrees almost
everywhere with a `σ(j_k : k ∈ S)`-measurable one. -/
theorem dec_exists_version (M : ABKModel d) (S : Set ℤ) {f : (ℤ → ShellField d) → ℝ}
    (hf : Measurable[completion M.P.toMeasure (shellsSigma d S)] f) :
    ∃ f₀, StronglyMeasurable[shellsSigma d S] f₀ ∧ f =ᵐ[M.P.toMeasure] f₀ := by
  classical
  have hae : AEMeasurable f M.P.toMeasure :=
    NullMeasurable.aemeasurable (hf.mono (AnomalousScaling.Root.completion_le_completedSigma M
      (shellsSigma_le_pi _)) le_rfl)
  have hm := measurePreserving_decMerge M Sᶜ
  refine ⟨_, stronglyMeasurable_integral_decMerge M S
    hae.measurable_mk.stronglyMeasurable, ?_⟩
  have h : ∀ᵐ x ∂M.P.toMeasure.prod M.P.toMeasure,
      hae.mk f (decMerge Sᶜ x) = f x.1 := by
    filter_upwards [ae_comp_decMerge_eq M S hf, hm.quasiMeasurePreserving.ae hae.ae_eq_mk]
      with x h1 h2
    exact h2.symm.trans h1
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  rw [integral_congr_ae hω, integral_const, probReal_univ, one_smul]

end AnomalousScaling.FirstOrder
