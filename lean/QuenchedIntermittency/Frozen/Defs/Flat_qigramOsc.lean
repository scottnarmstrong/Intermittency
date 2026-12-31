module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # `Flat.qigramOsc`

Source: *Quenched intermittency*, `sections/07-flat.tex:5-18`. -/

public noncomputable section

open MeasureTheory

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The centred field `U_a - (U_a)_Q`, where `(f)_Q = ⨍_Q f` is the average over `Q`. -/
@[expose] def qigramOsc (Q : Set (Fin d → ℝ)) (U : Fin d → (Fin d → ℝ) → ℝ) (a : Fin d)
    (x : Fin d → ℝ) : ℝ :=
  U a x - ⨍ y in Q, U a y

end QuenchedIntermittency.Flat
