module

public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.neZero_of_model
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Measurability.Cutoff
import LagrangianIntermittency.Continuity.Rep.Cube
import LagrangianIntermittency.Frozen.isContinuousRep_unique

/-! Proof of the theorem `LagrangianIntermittency.existsUnique_isContinuousRep_cube`
(`sections/01-statements.tex:37`): existence by `lirep_exists_cube`, uniqueness by
`isContinuousRep_unique`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_isContinuousRep_cube (M : ABKModel d) (m : ℤ) (x : Vec d) (l : ℤ)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    ∃! u, IsContinuousRep (cube x l) (cube_isDomain x l) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x l).2.1) ξ u := by
  have := neZero_of_model M
  obtain ⟨u, hu⟩ := Continuity.lirep_exists_cube M.shellPrefix.dimension x l M.nu_pos
    (FirstOrder.osa_symmPart_coeffField M.nu m ω)
    ((continuous_coeffField M.nu m ω).sub continuous_const)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x l).2.1) ξ
  exact ⟨u, hu, fun v hv ↦ LagrangianIntermittency.isContinuousRep_unique hv hu⟩

end

end LagrangianIntermittency.Provider
