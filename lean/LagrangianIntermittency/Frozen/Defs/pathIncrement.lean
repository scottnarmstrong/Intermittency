module

public import LagrangianIntermittency.Frozen.Defs.stoppedTime

/-! # `pathIncrement`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `𝖬_t = u(X_{t∧T(U)}) − u(X_0)` (`01-statements.tex:83`, `e.path.MA`). -/
@[expose] def pathIncrement (U : Set (Vec d)) (u : Vec d → ℝ) (t : ℝ≥0)
    (w : ContinuousPath (Vec d)) : ℝ :=
  u (w (stoppedTime U t w)) - u (w 0)

end

end LagrangianIntermittency
