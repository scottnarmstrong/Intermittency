module

import LagrangianIntermittency.Provider.existsUnique_isContinuousRep_cube
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.neZero_of_model
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep

/-! # `existsUnique_isContinuousRep_cube`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:37`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Definition 2.2(b) (`01-statements.tex:37`): for every viscosity, cutoff, slope and sample,
`u_m[ξ]` on a cube `x + □_l` (in particular `□_m`) has a unique continuous representative. -/
theorem existsUnique_isContinuousRep_cube (M : ABKModel d) (m : ℤ) (x : Vec d) (l : ℤ)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    ∃! u, IsContinuousRep (cube x l) (cube_isDomain x l) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x l).2.1) ξ u :=
  by exact LagrangianIntermittency.Provider.existsUnique_isContinuousRep_cube M m x l ξ ω

end

end LagrangianIntermittency
