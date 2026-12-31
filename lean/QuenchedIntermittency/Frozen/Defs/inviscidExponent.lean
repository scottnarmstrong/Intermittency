module

public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent

/-! # `inviscidExponent`

Source: *Quenched intermittency*, `sections/01-statements.tex:87-91`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The exponent `ξ_p` of the law `M` (e.inviscid.xi): the unique `x` with
`IsInviscidExponent M p x`. It is defined only for the orders at which the defining limit exists
and is the same for every unit `e′` ("defined for these orders only", `01-statements.tex:91`): the membership argument
`hp` is that `∃!`, which `inviscidExponents_wellDefined` supplies for every `p ∈ [2, p_*]`, `γ ≤ γ_B` (the source's
range; `γ_B`, `c_rg` are existential constants, so the range is passed as this `∃!`). No value is assigned anywhere
else. -/
@[expose] def inviscidExponent (M : ABKModel d) (p : ℝ) (hp : ∃! x : ℝ, IsInviscidExponent M p x) :
    ℝ :=
  Classical.choose hp.exists

end

end QuenchedIntermittency
