module

public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily

/-! # `stoppedTime`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The stopped time `t ∧ T(U)` of a path. -/
@[expose] def stoppedTime (U : Set (Vec d)) (t : ℝ≥0) (w : ContinuousPath (Vec d)) : ℝ≥0 :=
  (min (t : ℝ≥0∞) (ContinuousPath.exitTime U w)).toNNReal

end

end LagrangianIntermittency
