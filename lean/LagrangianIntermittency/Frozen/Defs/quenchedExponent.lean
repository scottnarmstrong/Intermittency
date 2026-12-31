module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import LagrangianIntermittency.Frozen.Defs.cellGradientSum

/-! # `quenchedExponent`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:300-305`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `ζ_p(n;ξ) = liminf_{m→∞} (−log₃ I_{m,n}(p;ξ)) / (m − n)` (`01-statements.tex:302`), in `EReal`, with
`log 0 = −∞` (`01-statements.tex:73`): `ENNReal.log`. -/
@[expose] def quenchedExponent (M : ABKModel d) (p : ℝ) (n : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : EReal :=
  Filter.liminf (fun m : ℤ ↦ -ENNReal.log (ENNReal.ofReal (cellGradientSum M p m n ξ ω)) *
    ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop

end

end LagrangianIntermittency
