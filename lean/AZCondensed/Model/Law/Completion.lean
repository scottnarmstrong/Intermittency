module

public import Algsuperdiff.Assumptions.ShellField.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! # Augmentation by ambient null events -/

public section

open MeasureTheory ProbabilityTheory MeasurableSpace
open Algsuperdiff.Frozen.Assumptions
open scoped symmDiff

namespace AZCondensed

/-- The filtration of entire shells through scale `L`, augmented by the ambient null sets. -/
@[reducible] noncomputable def lowerShellSigma {d : ℕ}
    (μ : Measure (ℤ → ShellField d)) (L : ℤ) : MeasurableSpace (ℤ → ShellField d) :=
  (⨆ k ≤ L, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance) ⊔
    MeasurableSpace.generateFrom {s | μ s = 0}

/-- Adjoining all ambient null events is precisely measurability modulo ambient a.e. equality. -/
theorem ambientCompletion_eq_eventuallyMeasurableSpace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) :
    m ⊔ generateFrom {s | μ s = 0} = eventuallyMeasurableSpace m (ae μ) := by
  apply le_antisymm
  · exact sup_le le_eventuallyMeasurableSpace
      (generateFrom_le fun s hs ↦ ⟨∅, @MeasurableSet.empty Ω m, ae_eq_empty.2 hs⟩)
  · intro s hs
    obtain ⟨t, ht, hst⟩ := hs
    have hn0 : MeasurableSet[generateFrom {s | μ s = 0}] (s ∆ t) :=
      measurableSet_generateFrom (measure_symmDiff_eq_zero_iff.mpr hst)
    have hn : MeasurableSet[m ⊔ generateFrom {s | μ s = 0}] (s ∆ t) :=
      (show generateFrom {s | μ s = 0} ≤ m ⊔ generateFrom {s | μ s = 0} from le_sup_right) _ hn0
    have ht' : MeasurableSet[m ⊔ generateFrom {s | μ s = 0}] t :=
      (show m ≤ m ⊔ generateFrom {s | μ s = 0} from le_sup_left) _ ht
    simpa only [symmDiff_symmDiff_cancel_right] using hn.symmDiff ht'

/-- Section 2.1 (completed independence). Independence of two sigma algebras persists after
augmentation by ambient null sets. -/
theorem indep_ambientCompletion {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {m n : MeasurableSpace Ω} (h : Indep m n μ) :
    Indep (m ⊔ generateFrom {s | μ s = 0}) (n ⊔ generateFrom {s | μ s = 0}) μ := by
  apply (Indep_iff _ _ μ).2
  intro s t hs ht
  rw [@ambientCompletion_eq_eventuallyMeasurableSpace Ω mΩ μ m] at hs
  rw [@ambientCompletion_eq_eventuallyMeasurableSpace Ω mΩ μ n] at ht
  obtain ⟨s', hs', hss'⟩ := hs
  obtain ⟨t', ht', htt'⟩ := ht
  rw [measure_congr (hss'.inter htt'), measure_congr hss', measure_congr htt']
  exact (Indep_iff _ _ _).1 h s' t' hs' ht'

end AZCondensed
