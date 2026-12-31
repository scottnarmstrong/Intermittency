module

import QuenchedIntermittency.Provider.extendCube_smul
public import QuenchedIntermittency.Frozen.Defs.extendCube

/-! # `extendCube_smul`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

theorem extendCube_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ)
    (f : Metric.closedBall (0 : Vec d) (1 / 2) → E) :
    extendCube (c • f) = c • extendCube f :=
  by exact QuenchedIntermittency.Provider.extendCube_smul c f

end

end QuenchedIntermittency
