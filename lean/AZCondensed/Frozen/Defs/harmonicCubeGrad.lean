module

public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.neZero_of_model
public import AZCondensed.Frozen.coeffField_isUniformlyElliptic
public import AZCondensed.Model.Basic.Domains

/-! # `harmonicCubeGrad` (Section 3.6)

 The weak gradient of F(z + □_m, ξ, 0, a_m). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

 /-- The weak gradient of F(z + □_m, ξ, 0, a_m). -/
def harmonicCubeGrad (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → Vec d :=
  haveI := neZero_of_model M
  let U := cube z m
  let hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  solutionGrad U hU (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) ξ 0

end

end AZCondensed
