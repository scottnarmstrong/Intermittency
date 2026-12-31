module

public import LagrangianIntermittency.Frozen.Defs.dissipation
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.chainOscillation
import IntermittentField.Frozen.eq_cubeMatrix_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.LocalStability.Reg.HarmonicComparison
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.A2.ChildPointwise

/-!
# The solution on a subcube

For a cube `Q = x + □_l ⊆ □_m` the solution `u_m[ξ]` of `□_m` restricts to an `H¹` weak solution `w` on `Q`
(the pattern of `IntermittentField.equi_cubeMatrix_sq_le`). The dissipation, the cell matrix and the
oscillation of `u_m[ξ]` on `Q` are those of `w` (`01-statements.tex:39–46`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 Algsuperdiff.Section4.Provider.ExcessDecay

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The restriction to `Q ⊆ □_m` of `u_m[ξ]` is an `H¹` weak solution with the same function, gradient. -/
theorem liratio_exists_restrict (M : ABKModel d) (m : ℤ) {x : Vec d} {l : ℤ}
    (hQ : cube x l ⊆ cube 0 m) (ξ : Vec d) (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    ∃ w : H1Function (cube x l),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x l) w 0 ∧
      volumeAverageVec (cube x l) w.grad =
        matVecMul (cubeMatrix M.nu_pos m 0 (cube x l) ω) ξ ∧
      (∀ P, P ⊆ cube x l → dissipation M m P ξ ω =
        M.nu * volumeAverage P (fun p ↦ vecNormSq (w.grad p))) ∧
      cubeOscillation (cube x l) l w.toFun =
        cubeOscillation (cube x l) l (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) := by
  let := neZero_of_model M
  obtain ⟨F, hFf, hFg, hF, _⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
    (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ
  let w := F.restrict (cube_isDomain x l).1 hQ
  have hgw : w.grad =ᵐ[volume.restrict (cube x l)]
      solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 :=
    ae_restrict_of_ae_restrict_of_subset hQ hFg
  have hfw : w.toFun =ᵐ[volume.restrict (cube x l)] TwoLevel.solutionFun (cube 0 m)
      (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 :=
    ae_restrict_of_ae_restrict_of_subset hQ hFf
  refine ⟨w, isDivFormWeakSolutionOn_restrict (cube_isDomain x l).1 hQ hF, ?_, fun P hP ↦ ?_,
    TwoLevel.twoLevel_cubeOscillation_congr l hfw⟩
  · rw [(eq_cubeMatrix_iff M.nu_pos m 0 (cube x l) (cube_isDomain x l) hQ ω _).1 rfl ξ]
    ext i
    change volumeAverage (cube x l) (fun p ↦ w.grad p i) = volumeAverage (cube x l) _
    unfold volumeAverage
    rw [integral_congr_ae (hgw.mono fun _ h ↦ congrFun h i)]
  · have h := integral_congr_ae (μ := volume.restrict P)
      ((ae_restrict_of_ae_restrict_of_subset hP hgw).mono fun _ h ↦ congrArg vecNormSq h)
    unfold dissipation volumeAverage
    simp only [integral_const_mul]
    rw [h]
    ring

end LagrangianIntermittency
