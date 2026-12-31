module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Inviscid.Cell.Cover

/-! # The AZ Dirichlet solution on `cube 0 m` as an SS weak solution on a sub-cube

Carrier conversion for the Hölder estimate (`05-peclet.tex:35-46`): the solution `u_m[ξ]` of AZ
(`TwoLevel.solutionFun`, Dirichlet datum `ℓ_ξ` on `□_m`) restricted to a cube `y + □_j ⊆ □_m` is a
weak solution `H1Function (openCube y (3^j))` of `-∇·a∇u = 0` in the sense of SS. -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay SpontaneousStochasticity

namespace LagrangianIntermittency

variable {d : ℕ} [NeZero d]

/-- For `ν > 0`, the solution `u_m[ξ]` of AZ, restricted to a cube `y + □_j ⊆ □_m` written as the SS
open cube of side `3^j`, is (a.e.) an `H¹` weak solution of `-∇·a_m∇u = 0` there. -/
theorem liholder_localSolution {ν : ℝ} (hν : 0 < ν) (m j : ℤ) (y : Vec d)
    (hsub : cube y j ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (openCube y ((3 : ℝ) ^ j)),
      IsDivFormWeakSolutionOn (coeffField ν m ω) (openCube y ((3 : ℝ) ^ j)) u 0 ∧
      u.toFun =ᵐ[volume.restrict (cube y j)]
        TwoLevel.solutionFun (cube (0 : Vec d) m) (cube_isDomain 0 m) (coeffField ν m ω)
          (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0 := by
  have hDom : IsOpenBoundedConvexDomain (cube (0 : Vec d) m) := by
    rw [cube_zero_eq]
    exact isOpenBoundedConvexDomain_openCubeSet _
  have hQ : cube y j = openCube y ((3 : ℝ) ^ j) := IntermittentField.ivcell_cube_eq_openCube y j
  obtain ⟨u, -, hu, -, hsol⟩ := Weighted.exists_h1_of_isWeakSolution hDom
    ((eq_solution_iff _ (cube_isDomain 0 m) (coeffField ν m ω)
      (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0 _).1 rfl)
  have hopen : IsOpen (openCube y ((3 : ℝ) ^ j)) := hQ ▸ (cube_isDomain y j).1
  have hsub' : openCube y ((3 : ℝ) ^ j) ⊆ cube (0 : Vec d) m := hQ ▸ hsub
  have hsol0 : IsDivFormWeakSolutionOn (coeffField ν m ω) (cube (0 : Vec d) m) u 0 := fun φ ↦
    (hsol φ).trans (congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) m))] with x hx
      rw [hx])))
  refine ⟨u.restrict hopen hsub', isDivFormWeakSolutionOn_restrict hopen hsub' hsol0, ?_⟩
  rw [hQ]
  exact (ae_restrict_of_ae_restrict_of_subset hsub' hu).mono fun x hx ↦ by
    rw [show (u.restrict hopen hsub').toFun x = u.toFun x from rfl]
    simpa only [TwoLevel.solutionFun] using hx

end LagrangianIntermittency
