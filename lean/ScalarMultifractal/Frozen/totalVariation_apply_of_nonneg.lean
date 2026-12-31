module

import ScalarMultifractal.Provider.totalVariation_apply_of_nonneg
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # `totalVariation_apply_of_nonneg`

Source: *The multifractal structure*, `sections/01-setting.tex:11`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace ScalarMultifractal

noncomputable section

/-- The total variation of a signed measure with nonnegative values is the signed measure itself. -/
theorem totalVariation_apply_of_nonneg {X : Type*} [MeasurableSpace X] (s : SignedMeasure X)
    (hs : ∀ E, MeasurableSet E → 0 ≤ s E) {E : Set X} (hE : MeasurableSet E) :
    s.totalVariation E = ENNReal.ofReal (s E) :=
  by exact ScalarMultifractal.Provider.totalVariation_apply_of_nonneg s hs hE

end

end ScalarMultifractal
