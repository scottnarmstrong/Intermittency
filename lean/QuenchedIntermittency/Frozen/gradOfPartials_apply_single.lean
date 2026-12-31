module

import QuenchedIntermittency.Provider.gradOfPartials_apply_single
public import QuenchedIntermittency.Frozen.Defs.gradOfPartials

/-! # `gradOfPartials_apply_single`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

theorem gradOfPartials_apply_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Vec d →L[ℝ] E) : gradOfPartials (fun l ↦ L (Pi.single l 1)) = L :=
  by exact QuenchedIntermittency.Provider.gradOfPartials_apply_single L

end

end QuenchedIntermittency
