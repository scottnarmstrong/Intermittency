module

public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.rotCube_isDomain
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Environment
import LagrangianIntermittency.Continuity.Rep.Cube
import LagrangianIntermittency.Continuity.Rep.Rotate
import LagrangianIntermittency.Frozen.isContinuousRep_unique

/-! Proof of the theorem `LagrangianIntermittency.existsUnique_isContinuousRep_rotCube`
(`sections/01-statements.tex:98-100`): the cube case for the pulled-back field
`a_m^{R,x} = a_m(ω^{R,x})` (`rigidPull_coeffField`), pushed forward by `lirep_rotCube_of_cube`;
uniqueness by `isContinuousRep_unique`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_isContinuousRep_rotCube (M : ABKModel d) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ) (x : Vec d) (l : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    ∃! u, IsContinuousRep (rotCube R x l) (rotCube_isDomain hR x l) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR x l).2.1) ξ u := by
  have := neZero_of_model M
  have hT := cube_zero_eq_preimage_rotCube hR x l
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR x l).2.1
  obtain ⟨u', hu'⟩ := Continuity.lirep_exists_cube M.shellPrefix.dimension (0 : Vec d) l M.nu_pos
    (a := rigidPull R x (coeffField M.nu m ω))
    (fun y ↦ by
      rw [rigidPull_coeffField hR]
      exact FirstOrder.osa_symmPart_coeffField M.nu m _ y)
    (by
      simp only [rigidPull_coeffField hR]
      exact (continuous_coeffField M.nu m _).sub continuous_const)
    (IsUniformlyElliptic.rigidPull hR hT ha) (matVecMul (matTranspose R) ξ)
  exact ⟨_, Continuity.lirep_rotCube_of_cube hR x l ha ξ hu',
    fun v hv ↦ LagrangianIntermittency.isContinuousRep_unique hv
      (Continuity.lirep_rotCube_of_cube hR x l ha ξ hu')⟩

end

end LagrangianIntermittency.Provider
