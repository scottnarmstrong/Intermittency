module

public import LagrangianIntermittency.Continuity.Closed.Patch
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Frozen.eq_solution_iff
import IntermittentField.Inviscid.Bridge.Continuity
import AnomalousScaling.Prelim.CountGeo.Paths
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-!
# The affine Dirichlet solution on a cube has a representative continuous up to the boundary

Carrier bridge between AZ (`cube x l`, `TwoLevel.solutionFun`) and SS (`axisCube z L`,
`IsMatrixDivFormWeakSolutionZerothOrderOn`), following IF `ivbridge_continuous_solution`
(`Inviscid/Bridge/Continuity.lean`) with the Hölder hypothesis replaced by continuity
(`licont_killed_cube_continuous`).
-/

public section

namespace LagrangianIntermittency.Continuity

open AnomalousScaling Homogenization MeasureTheory DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay SpontaneousStochasticity

variable {d : ℕ}

private theorem licont_cube_eq_axisCube (x : Vec d) (l : ℤ) :
    cube x l = axisCube (FractionalNecas.necasCubeCorner x ((3 : ℝ) ^ l)) ((3 : ℝ) ^ l) := by
  rw [← FractionalNecas.necas_cube_eq_axisCube, Classical.openCube_eq_supBall x (zpow_pos three_pos _)]
  ext y
  exact mem_cube_iff_norm_sub_lt

private theorem licont_axis_rep [NeZero d] (hd : 2 ≤ d) {U : Set (Vec d)} {z : Vec d} {L : ℝ}
    (hL : 0 < L) (hU : U = axisCube z L) (hDom : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {ν : ℝ} (hν : 0 < ν) {a : CoeffField d} (hsymm : ∀ y, symmPart (a y) = ν • (1 : Mat d))
    (hcont : Continuous fun y ↦ a y - ν • (1 : Mat d)) (ha : IsUniformlyElliptic U a) (ξ : Vec d)
    (u : H10Function U)
    (hu : ZeroTraceSobolev.ofH10Function u = solutionZeroTrace U hDom a ha ξ 0)
    (hweak : IsMatrixDivFormWeakSolutionZerothOrderOn a U u.toH1Function 0
      (fun y ↦ matVecMul (a y) ξ)) :
    ∃ v : Vec d → ℝ, ContinuousOn v (closure U) ∧
      (∀ y ∈ closure U \ U, v y = vecDot ξ y) ∧
      v =ᵐ[volume.restrict U] TwoLevel.solutionFun U hDom a ha ξ 0 := by
  subst U
  have hclose := IntermittentField.ivbridge_axisCube_closure z hL
  have hsplit : (fun y ↦ ν • (1 : Mat d) + (a y - ν • (1 : Mat d))) = a :=
    funext fun y ↦ add_sub_cancel _ _
  have hkc : ContinuousOn (fun y ↦ a y - ν • (1 : Mat d)) {x | MemAxisCubeClosure z L x} :=
    hcont.continuousOn
  have hGcont : Continuous fun y ↦ matVecMul (a y) ξ := by
    have : Continuous a := (hcont.add continuous_const).congr fun y ↦ sub_add_cancel _ _
    exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      ((this.matrix_elem i j)).mul continuous_const
  have hG : MemLp (fun y ↦ matVecMul (a y) ξ) ⊤ (volume.restrict (axisCube z L)) := by
    obtain ⟨B, hB⟩ := hDom.2.1.isCompact_closure.exists_bound_of_continuousOn hGcont.continuousOn
    exact MemLp.of_bound hGcont.aestronglyMeasurable B
      ((ae_restrict_mem hDom.1.measurableSet).mono fun y hy ↦ hB y (subset_closure hy))
  obtain ⟨v, hvc, hva, hvb⟩ := licont_killed_cube_continuous hd hL hν z hkc
    (fun y _ ↦ sub_scalar_one_isSkew_of_symmPart_eq (hsymm y)) MemLp.zero hG u
    (by rwa [hsplit])
  have hℓ : Continuous fun y : Vec d ↦ vecDot ξ y :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  refine ⟨fun y ↦ vecDot ξ y + v y, hℓ.continuousOn.add (hclose.symm ▸ hvc), ?_, ?_⟩
  · intro y hy
    have hc' : y ∈ {y | MemAxisCubeClosure z L y} := hclose ▸ hy.1
    change vecDot ξ y + v y = vecDot ξ y
    rw [hvb y hc' hy.2, add_zero]
  · have hval := u.toH1Function.coeFn_toScalarL2
    rw [← ZeroTraceSobolev.toL2_ofH10Function, hu] at hval
    filter_upwards [hva, hval] with y hy hy'
    exact congrArg (vecDot ξ y + ·) (hy.trans hy'.symm)

/-- On `cube x l` the zero-trace solution `solutionZeroTrace` is lifted by some `u ∈ H¹₀`, which is a
weak solution of `-∇·a(ξ + ∇u) = 0`. -/
theorem licont_exists_h10_lift_cube [NeZero d] (x : Vec d) (l : ℤ) {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) (ξ : Vec d) :
    ∃ u : H10Function (cube x l),
      ZeroTraceSobolev.ofH10Function u = solutionZeroTrace (cube x l) (cube_isDomain x l) a ha ξ 0 ∧
      IsWeakSolution (cube x l) a ξ 0 (ZeroTraceSobolev.ofH10Function u) := by
  obtain ⟨u, hu⟩ := Resolvent.killed_exists_h10_lift (Q := cube x l)
    (by rw [licont_cube_eq_axisCube]; exact isOpenBoundedConvexDomain_axisCube _ _)
    (solutionZeroTrace (cube x l) (cube_isDomain x l) a ha ξ 0)
  exact ⟨u, hu, hu ▸ (eq_solution_iff _ (cube_isDomain x l) a ha ξ 0 _).1 rfl⟩

/-- **Continuity up to the boundary, given the load form of the weak equation.** If `u ∈ H¹₀(cube x l)`
lifts the corrector `solutionZeroTrace` and satisfies `-∇·a∇u = ∇·(aξ)` weakly, the affine Dirichlet
solution `ℓ_ξ + u` has a representative continuous on the closed cube with boundary values `ℓ_ξ`. -/
theorem licont_continuous_solution_cube_of_load [NeZero d] (hd : 2 ≤ d) (x : Vec d) (l : ℤ) {ν : ℝ}
    (hν : 0 < ν) {a : CoeffField d} (hsymm : ∀ y, symmPart (a y) = ν • (1 : Mat d))
    (hcont : Continuous fun y ↦ a y - ν • (1 : Mat d)) (ha : IsUniformlyElliptic (cube x l) a)
    (ξ : Vec d) (u : H10Function (cube x l))
    (hu : ZeroTraceSobolev.ofH10Function u =
      solutionZeroTrace (cube x l) (cube_isDomain x l) a ha ξ 0)
    (hweak : IsMatrixDivFormWeakSolutionZerothOrderOn a (cube x l) u.toH1Function 0
      (fun y ↦ matVecMul (a y) ξ)) :
    ∃ v : Vec d → ℝ, ContinuousOn v (closure (cube x l)) ∧
      (∀ y ∈ closure (cube x l) \ cube x l, v y = vecDot ξ y) ∧
      v =ᵐ[volume.restrict (cube x l)]
        TwoLevel.solutionFun (cube x l) (cube_isDomain x l) a ha ξ 0 :=
  licont_axis_rep hd (L := (3 : ℝ) ^ l) (zpow_pos three_pos _) (licont_cube_eq_axisCube x l)
    (cube_isDomain x l) hν hsymm hcont ha ξ u hu hweak

end LagrangianIntermittency.Continuity
