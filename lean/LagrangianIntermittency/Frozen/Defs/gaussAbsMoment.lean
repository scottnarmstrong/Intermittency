module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # `gaussAbsMoment`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:385`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

/-- `𝔤_p = 𝔼|√2 Z|^p = 2^p π^{−1/2} Γ((p+1)/2)` (`01-statements.tex:385`, the closed form). -/
@[expose] def gaussAbsMoment (p : ℝ) : ℝ :=
  (2 : ℝ) ^ p * (Real.sqrt Real.pi)⁻¹ * Real.Gamma ((p + 1) / 2)

end

end LagrangianIntermittency
