module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import IntermittentField.Frozen.Defs.l2OnUnitCube
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_field

/-! # `Flat.qiflatS1_sol`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- `u_g`: the value part of `F(D, 0, g; a)`, the `H^1_0(D)` solution of `-∇·a∇u = ∇·g`. -/
@[expose] def qiflatS1_sol (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a)
    (g : Fin d → qiLittleHolder d) : Vec d → ℝ :=
  TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) a ha 0 (l2OnUnitCube (qiflatS1_field g))

end QuenchedIntermittency.Flat
