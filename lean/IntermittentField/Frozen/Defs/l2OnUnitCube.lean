module

public import AnomalousScaling.Frozen.cube_isDomain

/-! # `l2OnUnitCube`

Source: *The intermittent field*, `sections/01-statements.tex:411-418`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The datum `F ∈ L²(D; ℝ^d)` of a vector field `F` (`0` if `F ∉ L²(D)`, which does not occur for
the fields below: they are bounded and measurable on `D`). -/
@[expose] def l2OnUnitCube (F : Vec d → Vec d) : VectorL2 (cube (0 : Vec d) 0) :=
  by classical exact
    if h : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)) then h.toLp F else 0

end

end IntermittentField
