module

import LagrangianIntermittency.Provider.continuousSolution_eq
public import LagrangianIntermittency.Frozen.Defs.continuousSolution

/-! # `continuousSolution_eq`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:37`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Characterization of `continuousSolution`: it is the continuous representative wherever one
exists. -/
theorem continuousSolution_eq (M : ABKModel d) {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    {u : Vec d → ℝ}
    (hu : haveI := neZero_of_model M
      IsContinuousRep (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ u) :
    continuousSolution M m ξ ω = u :=
  by exact LagrangianIntermittency.Provider.continuousSolution_eq M hu

end

end LagrangianIntermittency
