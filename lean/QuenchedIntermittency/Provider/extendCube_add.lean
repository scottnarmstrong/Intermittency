module

public import QuenchedIntermittency.Frozen.Defs.extendCube

/-! Proof of the theorem `QuenchedIntermittency.extendCube_add` (`sections/01-statements.tex:163-167`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem extendCube_add {E : Type*} [AddZeroClass E]
    (f g : Metric.closedBall (0 : Vec d) (1 / 2) → E) :
    extendCube (f + g) = extendCube f + extendCube g := by
  funext y; simp only [extendCube, Pi.add_apply]; split_ifs <;> simp

end QuenchedIntermittency.Provider
