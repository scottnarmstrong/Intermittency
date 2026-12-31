module

public import SpontaneousStochasticity.Frozen.Defs.ShellSequence

/-! # `extendCube`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- A function on `D̄ = Metric.closedBall 0 (1/2)`, extended by `0` to `ℝ^d`. It is used only
through its derivatives at points of the open cube `D`, which depend only on its values on `D̄`. -/
@[expose] def extendCube {E : Type*} [Zero E] (f : Metric.closedBall (0 : Vec d) (1 / 2) → E) :
    Vec d → E :=
  fun x ↦ by
    classical exact if hx : x ∈ Metric.closedBall (0 : Vec d) (1 / 2) then f ⟨x, hx⟩ else 0

end

end QuenchedIntermittency
