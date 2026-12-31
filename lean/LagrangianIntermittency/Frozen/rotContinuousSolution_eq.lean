module

import LagrangianIntermittency.Provider.rotContinuousSolution_eq
public import LagrangianIntermittency.Frozen.Defs.rotContinuousSolution

/-! # `rotContinuousSolution_eq`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:98-100`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Characterization of `rotContinuousSolution`. -/
theorem rotContinuousSolution_eq (M : ABKModel d) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {m : ℤ} {e : Vec d} {ω : ℤ → ShellField d}
    {u : Vec d → ℝ}
    (hu : haveI := neZero_of_model M
      IsContinuousRep (rotCube R 0 m) (rotCube_isDomain hR 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR 0 m).2.1) e u) :
    rotContinuousSolution M hR m e ω = u :=
  by exact LagrangianIntermittency.Provider.rotContinuousSolution_eq M hR hu

end

end LagrangianIntermittency
