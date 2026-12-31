module

import QuenchedIntermittency.Provider.extendCube_add
public import QuenchedIntermittency.Frozen.Defs.extendCube

/-! # `extendCube_add`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

theorem extendCube_add {E : Type*} [AddZeroClass E]
    (f g : Metric.closedBall (0 : Vec d) (1 / 2) → E) :
    extendCube (f + g) = extendCube f + extendCube g :=
  by exact QuenchedIntermittency.Provider.extendCube_add f g

end

end QuenchedIntermittency
