module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! A measurable good event from an outer-measure bound on its complement. -/

public section

open MeasureTheory

namespace QuenchedIntermittency.Bridge.B2B

/-- The complement of a measurable hull of the bad set has the required probability. -/
theorem exists_measurable_good_event_of_bad_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {bad : Set Ω} {r : ℝ} (hr : 0 ≤ r)
    (hbad : P bad ≤ ENNReal.ofReal r) :
    ∃ G : Set Ω, MeasurableSet G ∧ ENNReal.ofReal (1 - r) ≤ P G ∧ G ⊆ badᶜ := by
  refine ⟨(toMeasurable P bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_,
    Set.compl_subset_compl.mpr (subset_toMeasurable P bad)⟩
  rw [prob_compl_eq_one_sub (measurableSet_toMeasurable ..), measure_toMeasurable,
    ENNReal.ofReal_sub _ hr, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hbad 1

end QuenchedIntermittency.Bridge.B2B
