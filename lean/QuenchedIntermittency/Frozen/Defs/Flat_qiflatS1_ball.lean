module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_semi

/-! # `Flat.qiflatS1_ball`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- The data of seminorm at most one. -/
@[expose] def qiflatS1_ball (d : ℕ) : Set (Fin d → qiLittleHolder d) := {g | qiflatS1_semi g ≤ 1}

end QuenchedIntermittency.Flat
