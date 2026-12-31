module

public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import Mathlib.MeasureTheory.OuterMeasure.AE

/-! # σ-algebras augmented by the null sets

The augmentation of `𝒢` is written `𝒢 ⊔ generateFrom {s | MeasurableSet s ∧ P s = 0}`, which is
the value of `augmentedFiltration` and `fieldFiltration` when `𝒢` is the generated σ-algebra. -/

public section

open MeasureTheory ProbabilityTheory Filter

namespace MatrixChaos

variable {Ω : Type*} {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A set of the augmented σ-algebra is a.e. equal to a set of `𝒢`. -/
theorem exists_measurableSet_ae_eq_of_sup_nullSets {s : Set Ω}
    (hs : MeasurableSet[𝒢 ⊔ MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}] s) :
    ∃ t, MeasurableSet[𝒢] t ∧ s =ᵐ[P] t := by
  have hle : 𝒢 ⊔ MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0} ≤
      eventuallyMeasurableSpace 𝒢 (ae P) :=
    sup_le le_eventuallyMeasurableSpace <| MeasurableSpace.generateFrom_le fun _ hu =>
      ⟨∅, @MeasurableSet.empty _ 𝒢, ae_eq_empty.2 hu.2⟩
  exact hle s hs

/-- A measurable function which is a.e. equal to a `𝒢`-measurable one is measurable for `𝒢`
augmented by the null sets. -/
theorem measurable_sup_nullSets_of_ae_eq {β : Type*} [MeasurableSpace β] (h𝒢 : 𝒢 ≤ mΩ)
    {f g : Ω → β} (hf : Measurable f) (hg : Measurable[𝒢] g) (h : f =ᵐ[P] g) :
    Measurable[𝒢 ⊔ MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}] f := by
  intro B hB
  have hnull : ∀ u : Set Ω, MeasurableSet u → (∀ ω ∈ u, f ω ≠ g ω) →
      MeasurableSet[𝒢 ⊔ MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}] u :=
    fun u hu hne => le_sup_right (a := 𝒢) _ <| MeasurableSpace.measurableSet_generateFrom
      ⟨hu, measure_mono_null hne (ae_iff.1 h)⟩
  have hgB : MeasurableSet (g ⁻¹' B) := h𝒢 _ (hg hB)
  have hsplit : f ⁻¹' B = (g ⁻¹' B \ (g ⁻¹' B \ f ⁻¹' B)) ∪ (f ⁻¹' B \ g ⁻¹' B) := by
    rw [Set.sdiff_sdiff_right_self, Set.inter_comm, Set.inter_union_sdiff]
  rw [hsplit]
  refine .union (.diff (le_sup_left (b := MeasurableSpace.generateFrom _) _ (hg hB))
    (hnull _ (hgB.diff (hf hB)) ?_)) (hnull _ ((hf hB).diff hgB) ?_)
  · rintro ω ⟨hgω, hfω⟩ he
    exact hfω (show f ω ∈ B from he ▸ hgω)
  · rintro ω ⟨hfω, hgω⟩ he
    exact hgω (show g ω ∈ B from he ▸ hfω)

/-- Augmenting a σ-algebra by the null sets preserves independence. -/
theorem Indep.sup_nullSets {m 𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} (h : Indep m 𝒢 P) :
    Indep m (𝒢 ⊔ MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}) P := by
  rw [Indep_iff] at h ⊢
  intro a s ha hs
  obtain ⟨t, ht, hst⟩ := exists_measurableSet_ae_eq_of_sup_nullSets hs
  rw [measure_congr (EventuallyEqSet.inter (ae_eq_refl a) hst), measure_congr hst]
  exact h a t ha ht

end MatrixChaos
