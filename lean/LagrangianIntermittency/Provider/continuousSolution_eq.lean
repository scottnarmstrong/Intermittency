module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
import LagrangianIntermittency.Frozen.isContinuousRep_unique

/-! Proof of the theorem `LagrangianIntermittency.continuousSolution_eq` (`sections/01-statements.tex:37`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem continuousSolution_eq (M : ABKModel d) {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    {u : Vec d → ℝ}
    (hu : haveI := neZero_of_model M
      IsContinuousRep (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ u) :
    continuousSolution M m ξ ω = u := by
  have := neZero_of_model M
  have h : ∃! u, IsContinuousRep (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ u :=
    ⟨u, hu, fun v hv ↦ isContinuousRep_unique hv hu⟩
  unfold continuousSolution
  simp only [h, ↓reduceDIte]
  exact isContinuousRep_unique (Classical.choose_spec h).1 hu

end LagrangianIntermittency.Provider
