module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `upperOscExponent`

Source: *The multifractal structure*, `sections/01-setting.tex:43`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `H^+_ξ(x)` (`01-setting.tex:43`): the upper limit of the same quotient. -/
@[expose] def upperOscExponent [NeZero d] (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1)
    (ω : ℤ → ShellField d) (x : Vec d) (_hx : x ∈ cube (0 : Vec d) 0) : EReal :=
  limsup (fun r : ℝ ↦ ENNReal.log (Metric.ediam (inviscidSolution 0 ξ ω '' Metric.ball x r)) /
    (Real.log r : EReal)) (𝓝[>] 0)

end

end ScalarMultifractal
