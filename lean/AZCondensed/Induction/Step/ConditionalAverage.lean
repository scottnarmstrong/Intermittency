module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic.Linarith

/-! # Integrating the signed error of the fresh conditional multiplier -/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.Induction

private theorem lintegral_completion_growth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ ω, f ω ∂μ.completion) = ∫⁻ ω, f ω ∂μ := by
  let m := (inferInstance : MeasurableSpace Ω)
  let m' := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ))
  have hle : m ≤ m' := fun _ hs ↦ hs.nullMeasurableSet
  have ht : @Measure.trim Ω m m' μ.completion hle = μ := by
    apply Measure.ext
    intro s hs
    exact trim_measurableSet_eq hle hs
  have hfm : AEMeasurable f (@Measure.trim Ω m m' μ.completion hle) := ht.symm ▸ hf
  exact (lintegral_trim_ae hle hfm).symm.trans (congrArg (fun ν : Measure Ω ↦ ∫⁻ ω, f ω ∂ν) ht)

/-- A finite nonnegative fresh moment lets one integrate its conditional
relative-error estimate on the completed probability space. -/
theorem integral_conditional_growth_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace (NullMeasurableSpace Ω μ)}
    (hm : m ≤ NullMeasurableSpace.instMeasurableSpace (μ := μ))
    {f g : Ω → ℝ} (hf : Integrable f μ) (hgm : @Measurable _ _ m _ g)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω)
    {a b : ℝ} (hab : 0 < a - b) (hb : 0 ≤ b)
    (he : let X := condLExp m μ.completion (fun ω ↦ ENNReal.ofReal (f ω))
          ∀ᵐ ω ∂μ.completion, X ω < ⊤ ∧ |(X ω).toReal - a * g ω| ≤ b * g ω) :
    Integrable g μ ∧ |(∫ ω, f ω ∂μ) - a * ∫ ω, g ω ∂μ| ≤ b * ∫ ω, g ω ∂μ := by
  let X := condLExp m μ.completion (fun ω ↦ ENNReal.ofReal (f ω))
  have hgm' : @Measurable (NullMeasurableSpace Ω μ) ℝ
      (NullMeasurableSpace.instMeasurableSpace (μ := μ)) inferInstance g :=
    hgm.mono hm le_rfl
  have hg : AEMeasurable g μ := (show NullMeasurable g μ from hgm').aemeasurable
  have hX : (∫⁻ ω, X ω ∂μ.completion) = ENNReal.ofReal (∫ ω, f ω ∂μ) := by
    have hfin : IsFiniteMeasure μ.completion := ⟨measure_lt_top μ Set.univ⟩
    exact (lintegral_condLExp hm μ.completion (fun ω ↦ ENNReal.ofReal (f ω))).trans
      ((lintegral_completion_growth μ hf.aemeasurable.ennreal_ofReal).trans
        (ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hf₀)).symm)
  have ha : 0 ≤ a + b := by linarith
  have hlow :
      ENNReal.ofReal (a - b) * (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) ≤
        ENNReal.ofReal (∫ ω, f ω ∂μ) := by
    rw [← lintegral_completion_growth μ hg.ennreal_ofReal, ← lintegral_const_mul' _ _ (by simp), ← hX]
    apply lintegral_mono_ae
    filter_upwards [he] with ω hω
    rw [← ENNReal.ofReal_mul hab.le]
    change X ω < ⊤ ∧ _ at hω
    calc
      _ ≤ ENNReal.ofReal (X ω).toReal := ENNReal.ofReal_le_ofReal (by linarith only [(abs_le.mp hω.2).1])
      _ = X ω := ENNReal.ofReal_toReal hω.1.ne
  have hgfin : (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top ((ENNReal.ofReal_pos.mpr hab).ne')] at hlow
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hlow)
  have hgi := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hg₀)).mp hgfin
  have hhigh :
      ENNReal.ofReal (∫ ω, f ω ∂μ) ≤ ENNReal.ofReal (a + b) *
        (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) := by
    rw [← lintegral_completion_growth μ hg.ennreal_ofReal, ← lintegral_const_mul' _ _ (by simp), ← hX]
    apply lintegral_mono_ae
    filter_upwards [he] with ω hω
    rw [← ENNReal.ofReal_mul ha]
    change X ω < ⊤ ∧ _ at hω
    calc
      X ω = ENNReal.ofReal (X ω).toReal := (ENNReal.ofReal_toReal hω.1.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [(abs_le.mp hω.2).2])
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg₀),
    ← ENNReal.ofReal_mul hab.le] at hlow
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg₀),
    ← ENNReal.ofReal_mul ha] at hhigh
  have h₁ := ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf₀) |>.mp hlow
  have h₂ := ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (integral_nonneg hg₀)) |>.mp hhigh
  exact ⟨hgi, abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩⟩

end AZCondensed.Induction
