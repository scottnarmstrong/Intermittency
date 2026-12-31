module

public import AnomalousScaling.Frozen.Defs.sigmaBar

/-! # `pecletNumber`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:278`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The Péclet number `Pe_m = σ̄_m / ν` of the cube `□_m` (`01-statements.tex:278`). -/
@[expose] def pecletNumber (M : ABKModel d) (m : ℤ) : ℝ :=
  sigmaBar M m / M.nu

end

end LagrangianIntermittency
