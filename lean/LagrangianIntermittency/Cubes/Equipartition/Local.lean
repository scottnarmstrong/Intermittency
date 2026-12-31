module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ParentReadout
public import AnomalousScaling.Exports.LagrangianP2Reg

/-! # Restriction of `u_m[ξ]` to a subcube (`03-cubes.tex:30`)

On `P = z + □_k ⊆ □_m` the solution `u_m[ξ]` of the Dirichlet problem of `cube 0 m` is an `H¹(P)` weak
solution of `-∇·a_m∇u = 0` whose gradient is `solutionGrad`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay

namespace LagrangianIntermittency

variable {d : ℕ}

theorem liequi_localSolution [NeZero d] {ν : ℝ} (hν : 0 < ν) (m k : ℤ) (z : Vec d)
    (hsub : cube z k ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (cube z k), IsDivFormWeakSolutionOn (coeffField ν m ω) (cube z k) u 0 ∧
      u.grad =ᵐ[volume.restrict (cube z k)] solutionGrad (cube 0 m) (cube_isDomain 0 m)
        (coeffField ν m ω) (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0 := by
  obtain ⟨F, -, hFg, hF, -⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
    (cube_isDomain 0 m) (coeffField ν m ω)
    (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ
  refine ⟨F.restrict (cube_isDomain z k).1 hsub,
    isDivFormWeakSolutionOn_restrict (cube_isDomain z k).1 hsub hF, ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub hFg

end LagrangianIntermittency
