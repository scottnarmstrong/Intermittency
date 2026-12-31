module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import LagrangianIntermittency.Frozen.Defs.cellGradientSum

/-! # `annealedExponent`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:330-336`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `ζ^ann_p(n;ξ)`: `ζ_p(n;ξ)` with `E[I_{m,n}(p;ξ)]` in place of `I_{m,n}(p;ξ)` (`01-statements.tex:332`). -/
@[expose] def annealedExponent (M : ABKModel d) (p : ℝ) (n : ℤ) (ξ : Vec d) : EReal :=
  Filter.liminf (fun m : ℤ ↦
    -ENNReal.log (∫⁻ ω, ENNReal.ofReal (cellGradientSum M p m n ξ ω) ∂M.P.toMeasure) *
      ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop

end

end LagrangianIntermittency
