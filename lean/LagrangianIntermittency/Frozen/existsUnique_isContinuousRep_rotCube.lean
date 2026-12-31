module

import LagrangianIntermittency.Provider.existsUnique_isContinuousRep_rotCube
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.rotCube_isDomain
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep

/-! # `existsUnique_isContinuousRep_rotCube`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:98-100`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Remark 2.6 (`01-statements.tex:98`): the same for the rotated cube `R(x + □_l)`, `R ∈ O(d)`. -/
theorem existsUnique_isContinuousRep_rotCube (M : ABKModel d) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ) (x : Vec d) (l : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    ∃! u, IsContinuousRep (rotCube R x l) (rotCube_isDomain hR x l) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR x l).2.1) ξ u :=
  by exact LagrangianIntermittency.Provider.existsUnique_isContinuousRep_rotCube M hR m x l ξ ω

end

end LagrangianIntermittency
