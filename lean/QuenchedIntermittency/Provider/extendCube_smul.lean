module

public import QuenchedIntermittency.Frozen.Defs.extendCube

/-! Proof of the theorem `QuenchedIntermittency.extendCube_smul` (`sections/01-statements.tex:163-167`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem extendCube_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ)
    (f : Metric.closedBall (0 : Vec d) (1 / 2) → E) :
    extendCube (c • f) = c • extendCube f := by
  funext y; simp only [extendCube, Pi.smul_apply]; split_ifs <;> simp

end QuenchedIntermittency.Provider
