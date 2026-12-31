module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Nonnegative integration over the canonical and completed shell laws. -/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.Slopes

/-- Completion preserves the nonnegative integral. Every measurable minorant
on the completed space agrees a.e. with a measurable minorant on the
original space. -/
theorem remainder_lintegral_completion_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂μ.completion) = ∫⁻ ω, f ω ∂μ := by
  let m := (inferInstance : MeasurableSpace Ω)
  let m' := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ))
  have hle : m ≤ m' := fun _ hs ↦ hs.nullMeasurableSet
  have ht : @Measure.trim Ω m m' μ.completion hle = μ := by
    apply Measure.ext
    intro s hs
    exact trim_measurableSet_eq hle hs
  have htrim (g : Ω → ℝ≥0∞) (hg : AEMeasurable g μ) :
      (∫⁻ ω, g ω ∂μ.completion) = ∫⁻ ω, g ω ∂μ := by
    have hg' : AEMeasurable g (@Measure.trim Ω m m' μ.completion hle) := ht.symm ▸ hg
    exact (lintegral_trim_ae hle hg').symm.trans (congrArg (fun μ ↦ ∫⁻ ω, g ω ∂μ) ht)
  apply le_antisymm
  · obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ.completion f
    let g' : Ω → ℝ≥0∞ := g
    have hg' : NullMeasurable g' μ := fun s hs ↦ hg hs
    exact (hfg.trans (htrim g' hg'.aemeasurable)).trans_le (lintegral_mono hgf)
  · obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ f
    exact (hfg.trans (htrim g hg.aemeasurable).symm).trans_le
      (lintegral_mono (μ := μ.completion) hgf)

end AZCondensed.Slopes
