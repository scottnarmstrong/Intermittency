module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiLittleHolder
public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_seminorm

/-! # `Flat.qiflatS1_semi`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- The seminorm `[g]_{C^{0,1/2}}` of `g ∈ X^d`: the sum of the seminorms of the components. -/
@[expose] def qiflatS1_semi (g : Fin d → qiLittleHolder d) : ℝ := ∑ i, qiholder_seminorm (g i).1

end QuenchedIntermittency.Flat
