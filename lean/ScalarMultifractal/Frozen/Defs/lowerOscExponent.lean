module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `lowerOscExponent`

Source: *The multifractal structure*, `sections/01-setting.tex:43`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `H^-_ξ(x)` (`01-setting.tex:43`): the lower limit, as `r ↓ 0`, of
`log osc_{B(x,r)} u_ξ / log r`, where `u_ξ = inviscidSolution 0 ξ ω`,
`osc_B u = sup_B u − inf_B u = Metric.ediam (u '' B)` and `B(x,r) = x + (−r, r)^d` (`Metric.ball` on
`Vec d`), for a unit `ξ` and `x ∈ D`. In `EReal` with `log 0 = −∞`: it is `+∞` if `u_ξ` is constant
near `x` (`01-setting.tex:43`). -/
@[expose] def lowerOscExponent [NeZero d] (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1)
    (ω : ℤ → ShellField d) (x : Vec d) (_hx : x ∈ cube (0 : Vec d) 0) : EReal :=
  liminf (fun r : ℝ ↦ ENNReal.log (Metric.ediam (inviscidSolution 0 ξ ω '' Metric.ball x r)) /
    (Real.log r : EReal)) (𝓝[>] 0)

end

end ScalarMultifractal
