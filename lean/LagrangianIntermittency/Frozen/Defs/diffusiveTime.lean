module

public import AnomalousScaling.Frozen.Defs.sigmaBar

/-! # `diffusiveTime`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:39-47`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The diffusive time `τ_n = 3^{2n} / σ̄_n` of the scale `n` (`01-statements.tex:47`,
`e.cells.time`). -/
@[expose] def diffusiveTime (M : ABKModel d) (n : ℤ) : ℝ :=
  (3 : ℝ) ^ (2 * n) / sigmaBar M n

end

end LagrangianIntermittency
