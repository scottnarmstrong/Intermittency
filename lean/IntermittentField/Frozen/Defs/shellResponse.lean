module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.const_isUniformlyElliptic
public import IntermittentField.Frozen.Defs.l2OnUnitCube

/-! # `shellResponse`

Source: *The intermittent field*, `sections/01-statements.tex:412-414`. -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `v ∈ H¹₀(D)` with `−Δ v = ∇·F` in `D` (AZ's `TwoLevel.solutionFun` with `a = I`, `ξ = 0`, datum
`F`; an a.e. representative on `D`). For `F = J_i e` this is `v_{i,e} = ψ_i · e` of (e.F.psi). Its
gradient is `shellResponseGrad F` (AZ's `solutionGrad`, same solver and datum). -/
@[expose] def shellResponse [NeZero d] (F : Vec d → Vec d) : Vec d → ℝ :=
  TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (fun _ ↦ (1 : ℝ) • (1 : Mat d))
    (const_isUniformlyElliptic one_pos _) 0 (l2OnUnitCube F)

end

end IntermittentField
