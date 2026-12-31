module

public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.rotCube_isDomain
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep

/-! # `rotContinuousSolution`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:98-100`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The continuous representative of `u^R ∈ ℓ_e + H¹₀(R□_m)` (`01-statements.tex:98`), extended by
`ℓ_e` outside `R□_m`; chosen from `∃!` (`existsUnique_isContinuousRep_rotCube`). -/
@[expose] def rotContinuousSolution (M : ABKModel d) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ) (e : Vec d) (ω : ℤ → ShellField d) :
    Vec d → ℝ :=
  haveI := neZero_of_model M
  by classical exact
    if h : (∃! u, IsContinuousRep (rotCube R 0 m) (rotCube_isDomain hR 0 m)
        (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω
          (rotCube_isDomain hR 0 m).2.1) e u)
    then Classical.choose h else fun x ↦ vecDot e x

end

end LagrangianIntermittency
