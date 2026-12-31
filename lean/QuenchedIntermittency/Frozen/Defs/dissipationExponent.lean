module

public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent

/-! # `dissipationExponent`

Source: *Quenched intermittency*, `sections/01-statements.tex:87-91`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The exponent `μ_q` of the law `M` (e.inviscid.xi): the unique `x` with
`IsDissipationExponent M q x`, defined only where it is unique (`hq`;
`inviscidExponents_wellDefined` supplies it for every `q ∈ [1, p_*/2]`, `γ ≤ γ_B`; `01-statements.tex:91`). -/
@[expose] def dissipationExponent (M : ABKModel d) (q : ℝ)
    (hq : ∃! x : ℝ, IsDissipationExponent M q x) : ℝ :=
  Classical.choose hq.exists

end

end QuenchedIntermittency
