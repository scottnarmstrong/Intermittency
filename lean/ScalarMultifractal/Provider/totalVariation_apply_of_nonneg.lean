module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Proof of `ScalarMultifractal.totalVariation_apply_of_nonneg` (`sections/01-setting.tex:11`). -/

public section

open MeasureTheory
open scoped ENNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- The total variation of a signed measure with nonnegative values is the signed measure itself. -/
theorem totalVariation_apply_of_nonneg {X : Type*} [MeasurableSpace X] (s : SignedMeasure X)
    (hs : ∀ E, MeasurableSet E → 0 ≤ s E) {E : Set X} (hE : MeasurableSet E) :
    s.totalVariation E = ENNReal.ofReal (s E) := by
  have hle : 0 ≤[Set.univ] s := by
    rw [VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ]
    intro F hF _
    simpa using hs F hF
  have hnorm : ∀ F, MeasurableSet F → ‖s F‖ₑ = ENNReal.ofReal (s F) := by
    intro F hF
    rw [← ofReal_norm, Real.norm_of_nonneg (hs F hF)]
  apply le_antisymm
  · set m := s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hle
    have hm : ∀ F, MeasurableSet F → m F = ENNReal.ofReal (s F) := by
      intro F hF
      rw [SignedMeasure.toMeasureOfZeroLE_apply _ _ _ hF]
      simp only [Set.univ_inter]
      rw [ENNReal.ofReal_eq_coe_nnreal (hs F hF)]
    rw [SignedMeasure.totalVariation_eq_variation, ← hm E hE]
    refine VectorMeasure.variation_apply_le_of_forall_enorm_le hE fun F hF _ ↦ ?_
    rw [hnorm F hF, hm F hF]
  · rw [← hnorm E hE]
    exact SignedMeasure.enorm_le_totalVariation s E

end

end ScalarMultifractal.Provider
