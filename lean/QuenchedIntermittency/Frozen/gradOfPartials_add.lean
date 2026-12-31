module

import QuenchedIntermittency.Provider.gradOfPartials_add
public import QuenchedIntermittency.Frozen.Defs.gradOfPartials

/-! # `gradOfPartials_add`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

theorem gradOfPartials_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : Fin d → E) :
    gradOfPartials (a + b) = gradOfPartials a + gradOfPartials b :=
  by exact QuenchedIntermittency.Provider.gradOfPartials_add a b

end

end QuenchedIntermittency
