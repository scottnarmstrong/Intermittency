module

import QuenchedIntermittency.Provider.dissipationExponent_spec
public import QuenchedIntermittency.Frozen.Defs.dissipationExponent

/-! # `dissipationExponent_spec`

Source: *Quenched intermittency*, `sections/01-statements.tex:87-91`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Characterization of `dissipationExponent`: `μ_q` has the defining property and is the only
number which has it. -/
theorem dissipationExponent_spec {M : ABKModel d} {q : ℝ}
    (hq : ∃! x : ℝ, IsDissipationExponent M q x) :
    IsDissipationExponent M q (dissipationExponent M q hq) ∧
      ∀ y : ℝ, IsDissipationExponent M q y → y = dissipationExponent M q hq :=
  by exact QuenchedIntermittency.Provider.dissipationExponent_spec hq

end

end QuenchedIntermittency
