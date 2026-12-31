module

public import SpontaneousStochasticity.Frozen.Defs.ShellSequence

/-! # `gradOfPartials`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The linear map `v ↦ ∑_l v_l a_l` of `ℝ^d` into `E` with the columns `a_l` (a gradient given by
its partial derivatives `a_l = ∂_l`). -/
@[expose] def gradOfPartials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin d → E) : Vec d →L[ℝ] E :=
  ∑ l, (ContinuousLinearMap.proj l : Vec d →L[ℝ] ℝ).smulRight (a l)

end

end QuenchedIntermittency
