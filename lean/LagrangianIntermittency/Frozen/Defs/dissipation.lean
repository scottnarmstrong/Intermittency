module

public import IntermittentField.Frozen.Defs.energyTensor

/-! # `dissipation`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:39-47`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The dissipation `D_Q[ξ] = ⨍_Q ν |∇u_m[ξ]|²` of `u_m[ξ]` in a cube `Q ⊆ □_m`
(`01-statements.tex:44`, `e.cells.B`); `ν = M.nu`, `∇u_m[ξ]` is AZ's `solutionGrad` of `cube 0 m`
with the field `a_m`. -/
@[expose] def dissipation (M : ABKModel d) (m : ℤ) (Q : Set (Vec d)) (ξ : Vec d)
    (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  volumeAverage Q fun x ↦ M.nu * vecNormSq (solutionGrad (cube 0 m) (cube_isDomain 0 m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x)

end

end LagrangianIntermittency
