module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Conditional substitution for a measurable parameter and an independent field. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AZCondensed.Fresh.Multiplier

private theorem lintegral_independent_parameter
    {Ω A V : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → A} (hX : AEMeasurable X μ) {Y : Ω → V × ℝ≥0∞}
    (hY : Measurable Y) (hYX : Y ⟂ᵢ[μ] X) {f : V × A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, (Y ω).2 * (∫⁻ a, f ((Y ω).1, a) ∂μ.map X) ∂μ) =
      ∫⁻ ω, (Y ω).2 * f ((Y ω).1, X ω) ∂μ := by
  let G (v : V) := ∫⁻ a, f (v, a) ∂μ.map X
  have hG : Measurable G := hf.lintegral_prod_right'
  let F (z : (V × ℝ≥0∞) × A) := z.1.2 * f (z.1.1, z.2)
  have hF : Measurable F :=
    (measurable_snd.comp measurable_fst).mul
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  calc
    (∫⁻ ω, (Y ω).2 * G (Y ω).1 ∂μ) = ∫⁻ z, z.2 * G z.1 ∂μ.map Y :=
      (lintegral_map (measurable_snd.mul (hG.comp measurable_fst)) hY).symm
    _ = ∫⁻ z, F z ∂(μ.map Y).prod (μ.map X) := by
      rw [lintegral_prod _ hF.aemeasurable]
      apply lintegral_congr
      intro z
      exact (lintegral_const_mul z.2
        (hf.comp (measurable_const.prodMk measurable_id))).symm
    _ = ∫⁻ ω, (Y ω).2 * f ((Y ω).1, X ω) ∂μ := by
      have hmap := hYX.map_prod_eq_prod_map_map hY.aemeasurable hX
      rw [← hmap]
      exact lintegral_map' hF.aemeasurable (hY.aemeasurable.prodMk hX)

/-- Proposition 4.5 (conditional substitution). To condition a nonnegative function of a past-measurable
parameter and an independent fresh variable, integrate over the fresh variable with the parameter held fixed. -/
theorem condLExp_comp_independent_ae_eq
    {Ω A V : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X : Ω → A} (hX : AEMeasurable X μ) {η : Ω → V} (hη : Measurable[m] η)
    (hind : Indep m (mA.comap X) μ) {f : V × A → ℝ≥0∞} (hf : Measurable f) :
    condLExp m μ (fun ω ↦ f (η ω, X ω)) =ᵐ[μ]
      fun ω ↦ ∫⁻ y, f (η ω, X y) ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  let G (v : V) := ∫⁻ a, f (v, a) ∂μ.map X
  have hG : Measurable G := hf.lintegral_prod_right'
  have hGX (v : V) : G v = ∫⁻ y, f (v, X y) ∂μ :=
    lintegral_map' (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable hX
  simp_rw [← hGX]
  symm
  refine ae_eq_condLExp hm μ _ (hG.comp hη) fun s hs ↦ ?_
  let j : Ω → ℝ≥0∞ := s.indicator fun _ ↦ 1
  let Y (ω : Ω) : V × ℝ≥0∞ := (η ω, j ω)
  have hY : Measurable[m] Y := hη.prodMk (measurable_const.indicator hs)
  have hY' : Measurable Y := hY.mono hm le_rfl
  have hYX : Y ⟂ᵢ[μ] X := by
    refine (indepFun_iff_measure_inter_preimage_eq_mul).2 fun u v hu hv ↦ ?_
    exact (Indep_iff _ _ _).1 hind _ _ (hY hu) ⟨v, hv, rfl⟩
  have hEq (u : Ω → ℝ≥0∞) :
      (∫⁻ ω in s, u ω ∂μ) = ∫⁻ ω, j ω * u ω ∂μ := by
    rw [← lintegral_indicator (hm s hs)]
    apply lintegral_congr
    intro ω
    by_cases h : ω ∈ s <;> simp [j, h]
  rw [hEq, hEq]
  exact lintegral_independent_parameter hX hY' hYX hf

end AZCondensed.Fresh.Multiplier

