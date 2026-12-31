module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.frobNorm
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg

/-! # `cellGradientAvg`

Source: *The multifractal structure*, `sections/01-setting.tex:31`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `G_N(p) = ⨍_{Q ∈ 𝒞_{−N}(A_*)} |B_Q|^p` (e.setting.EGJ, `01-setting.tex:31`) for `p = 2q > 0` and
`N ≥ 2`, at `m = 0`, `ν = 0`: `B_Q = 𝔹_Q` with the Frobenius norm for `τ` (`s = none`),
`B_Q = 𝔹_Q ξ` for `μ_ξ` (`s = some ξ`, the `inviscidSpatialAvg`). `𝔹_Q` is IF's
`inviscidCellMatrix`. -/
@[expose] def cellGradientAvg [NeZero d] (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    (p : ℝ) (_hp : 0 < p) (N : ℤ)
    (hN : 2 ≤ N) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  match s with
  | none => ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
      frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ p)
  | some ξ => ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ.1 ω)

end

end ScalarMultifractal
