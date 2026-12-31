module

public import QuenchedIntermittency.Frozen.Defs.Flat_qigramOsc

/-! # `Flat.qigramMatrix`

Source: *Quenched intermittency*, `sections/07-flat.tex:5-18`. -/

public noncomputable section

open MeasureTheory

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- `G_Q(U)_{ab} = ⨍_Q (U_a - (U_a)_Q)(U_b - (U_b)_Q)` ((9.1)). -/
@[expose] def qigramMatrix (Q : Set (Fin d → ℝ)) (U : Fin d → (Fin d → ℝ) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ ⨍ x in Q, qigramOsc Q U a x * qigramOsc Q U b x

end QuenchedIntermittency.Flat
