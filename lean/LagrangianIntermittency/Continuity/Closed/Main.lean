module

public import LagrangianIntermittency.Continuity.Closed.Solution
public import IntermittentField.Inviscid.Bridge.Continuity

/-!
# Continuity up to the boundary of the affine Dirichlet solution on a cube

For a continuous coefficient field with symmetric part `ν • 1`, the solution `ℓ_ξ + u` of the affine
Dirichlet problem on `cube x l` has a representative continuous on the closed cube with boundary
values `ℓ_ξ`. The weak equation for the corrector in load form comes from IntermittentField's
`ivbridge_affine_load`.
-/

public section

namespace LagrangianIntermittency.Continuity

open AnomalousScaling Homogenization MeasureTheory

/-- **Continuity up to the boundary** (07:23). -/
theorem licont_continuous_solution_cube {d : ℕ} [NeZero d] (hd : 2 ≤ d) (x : Vec d) (l : ℤ)
    {ν : ℝ} (hν : 0 < ν) {a : CoeffField d}
    (hsymm : ∀ y, symmPart (a y) = ν • (1 : Mat d))
    (hcont : Continuous fun y ↦ a y - ν • (1 : Mat d))
    (ha : IsUniformlyElliptic (cube x l) a) (ξ : Vec d) :
    ∃ v : Vec d → ℝ, ContinuousOn v (closure (cube x l)) ∧
      (∀ y ∈ closure (cube x l) \ cube x l, v y = vecDot ξ y) ∧
      v =ᵐ[volume.restrict (cube x l)]
        TwoLevel.solutionFun (cube x l) (cube_isDomain x l) a ha ξ 0 := by
  obtain ⟨u, hu, hw⟩ := licont_exists_h10_lift_cube x l ha ξ
  exact licont_continuous_solution_cube_of_load hd x l hν hsymm hcont ha ξ u hu
    (IntermittentField.ivbridge_affine_load (cube_isDomain x l).2.1 ha ξ u hw)

end LagrangianIntermittency.Continuity
