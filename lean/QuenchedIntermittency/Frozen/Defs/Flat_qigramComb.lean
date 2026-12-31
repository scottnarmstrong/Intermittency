module

public import QuenchedIntermittency.Frozen.Defs.Flat_qigramOsc

/-! # `Flat.qigramComb`

Source: *Quenched intermittency*, `sections/07-flat.tex:5-18`. -/

public noncomputable section

open MeasureTheory

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The oscillation of the combination `U_ξ = ∑ ξ_a U_a`, written through the centred fields. -/
@[expose] def qigramComb (Q : Set (Fin d → ℝ)) (U : Fin d → (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ a, ξ a * qigramOsc Q U a x

end QuenchedIntermittency.Flat
