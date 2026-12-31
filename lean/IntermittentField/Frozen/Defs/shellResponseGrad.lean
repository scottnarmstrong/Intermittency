module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.const_isUniformlyElliptic
public import IntermittentField.Frozen.Defs.l2OnUnitCube

/-! # `shellResponseGrad`

Source: *The intermittent field*, `sections/01-statements.tex:411-418`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `∇v` for the solution `v ∈ H¹₀(D)` of `−Δ v = ∇·F` in `D` (AZ's `solutionGrad` with `a = I`,
`ξ = 0`, datum `F`): `V_i e` for `F = J_i e`, and `−P_D F` in general. -/
@[expose] def shellResponseGrad [NeZero d] (F : Vec d → Vec d) : Vec d → Vec d :=
  solutionGrad (cube 0 0) (cube_isDomain 0 0) (fun _ ↦ (1 : ℝ) • (1 : Mat d))
    (const_isUniformlyElliptic one_pos _) 0 (l2OnUnitCube F)

end

end IntermittentField
