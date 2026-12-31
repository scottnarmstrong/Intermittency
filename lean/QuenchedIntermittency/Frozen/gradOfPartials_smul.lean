module

import QuenchedIntermittency.Provider.gradOfPartials_smul
public import QuenchedIntermittency.Frozen.Defs.gradOfPartials

/-! # `gradOfPartials_smul`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

theorem gradOfPartials_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (a : Fin d → E) : gradOfPartials (c • a) = c • gradOfPartials a :=
  by exact QuenchedIntermittency.Provider.gradOfPartials_smul c a

end

end QuenchedIntermittency
