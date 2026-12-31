module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.inviscidSolution
public import ScalarMultifractal.Frozen.Defs.pairIncrementAvg

/-! # `cellIncrementAvg`

Source: *The multifractal structure*, `sections/01-setting.tex:32`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `J_N(p)` (e.setting.EGJ, `01-setting.tex:28, 32`) at `m = 0`, `ν = 0`: `u = u_ξ = inviscidSolution 0 ξ ω`
for `μ_ξ` (`s = some ξ`), and `u = (u_{e_1}, …, u_{e_d})` with the Euclidean norm for `τ` (`s = none`). -/
@[expose] def cellIncrementAvg [NeZero d] (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    (p : ℝ) (hp : 0 < p) (N : ℤ)
    (hN : 2 ≤ N) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  match s with
  | none => pairIncrementAvg (fun x ↦ (WithLp.toLp 2 fun a : Fin d ↦
      inviscidSolution 0 (Pi.single a 1) ω x : EuclideanSpace ℝ (Fin d))) p hp N hN
  | some ξ => pairIncrementAvg (inviscidSolution 0 ξ.1 ω) p hp N hN

end

end ScalarMultifractal
