module

public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.neZero_of_model
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep

/-! # `continuousSolution`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:37`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The continuous representative of `u_m[ξ]` on `□̄_m` (`01-statements.tex:37`), extended by `ℓ_ξ`
outside `□_m`: chosen from `∃!` (`existsUnique_isContinuousRep_cube`); the branch `ℓ_ξ` is never
taken once that theorem is proved. -/
@[expose] def continuousSolution (M : ABKModel d) (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    Vec d → ℝ :=
  haveI := neZero_of_model M
  by classical exact
    if h : (∃! u, IsContinuousRep (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ u)
    then Classical.choose h else fun x ↦ vecDot ξ x

end

end LagrangianIntermittency
