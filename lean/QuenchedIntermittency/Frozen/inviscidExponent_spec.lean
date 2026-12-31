module

import QuenchedIntermittency.Provider.inviscidExponent_spec
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent

/-! # `inviscidExponent_spec`

Source: *Quenched intermittency*, `sections/01-statements.tex:87-91`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Characterization of `inviscidExponent`: `ξ_p` has the defining property and is the only number
which has it. -/
theorem inviscidExponent_spec {M : ABKModel d} {p : ℝ} (hp : ∃! x : ℝ, IsInviscidExponent M p x) :
    IsInviscidExponent M p (inviscidExponent M p hp) ∧
      ∀ y : ℝ, IsInviscidExponent M p y → y = inviscidExponent M p hp :=
  by exact QuenchedIntermittency.Provider.inviscidExponent_spec hp

end

end QuenchedIntermittency
