module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.Foundations.CoerciveH1
import Homogenization.Sobolev.Foundations.MeanZero

/-! The harmonic cutoff response as a weak solution pair with zero forcing. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem h10_gradient_ae {U : Set (Vec d)} (v : H10Function U) :
    v.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v)) := by
  rw [ZeroTraceSobolev.gradient_ofH10Function]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
    v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
  rw [hx, hy]
  rfl

/-- The harmonic loading has a Sobolev weak solution representative on its own cube. -/
theorem exists_harmonicCubeFun_weakPair (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (e : Vec d) :
    ∃ u : H1Function (cube z m),
      u.toFun =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω e ∧
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u (0 : VectorL2 (cube z m)) := by
  have := neZero_of_model M
  let U := cube z m
  have hU : IsOpenBoundedConvexDomain U := by
    change IsOpenBoundedConvexDomain (cube z m)
    rw [Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let a := coeffField M.nu m ω
  let hD : IsOpen U ∧ Bornology.IsBounded U := ⟨hU.isOpen, hU.isBoundedDomain.isBounded⟩
  let ha : IsUniformlyElliptic U a := coeffField_isUniformlyElliptic M.nu_pos m ω hD.2
  let w := solutionZeroTrace U hD a ha e 0
  obtain ⟨v, hval, hgrad⟩ := ZeroTraceSobolev.exists_h10Function hU w
  let L := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain e
  have hv : v.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) := by
    simpa only [ZeroTraceSobolev.gradient_ofH10Function, hgrad] using h10_gradient_ae v
  refine ⟨L + v.toH1Function, ?_, ?_⟩
  · filter_upwards [v.toH1Function.coeFn_toScalarL2] with x hx
    change L x + v.toH1Function x = vecDot e x + ZeroTraceSobolev.toL2 w x
    rw [← hval, hx, H1Function.affineOnIsSobolevRegularDomain_apply]
    rfl
  · intro t
    have h := (eq_solution_iff U hD a ha e 0 w).1 rfl (ZeroTraceSobolev.ofH10Function t)
    have ht := h10_gradient_ae t
    have hz : (∫ x in U, vecDot ((0 : VectorL2 U) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function t)) x)) =
        ∫ x in U, vecDot ((0 : VectorL2 U) x) (t.toH1Function.grad x) :=
      integral_congr_ae (ht.mono fun _ hx ↦ congrArg (vecDot _) hx.symm)
    rw [hz] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hv, ht] with x hx hxt
    simp only [H1Function.add_grad, show L.grad x = e from
      H1Function.affineOnIsSobolevRegularDomain_grad _ _ _, hx, hxt, a]

end AZCondensed.Local.Response
