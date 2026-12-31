module

public import AZCondensed.Frozen.Defs.freshSolutionFun
public import AZCondensed.Frozen.Defs.freshTensor
import AZCondensed.Frozen.ae_eq_freshTensor_iff
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.Foundations.CoerciveH1
import Homogenization.Sobolev.Foundations.MeanZero

/-! Sobolev realization of the fresh response after subtracting an affine slope. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

/-- On each nested cube the fresh response minus an affine function has weak
gradient given by the action of the fresh tensor plus the affine gradient. -/
theorem exists_fresh_sub_affine_H1 (M : ABKModel d) (x z : Vec d) (m L : ℤ)
    (hsub : cube z L ⊆ cube x m) (g : ℕ) (ω : ℤ → ShellField d) (e s : Vec d) :
    ∃ u : H1Function (cube z L),
      u.toFun =ᵐ[volume.restrict (cube z L)] (fun y ↦ freshSolutionFun M x m g ω e y - vecDot s y) ∧
      u.grad =ᵐ[volume.restrict (cube z L)] (fun y ↦ e - s + matVecMul (freshTensor M x m g ω y) e) := by
  have := neZero_of_model M
  let U := cube x m
  let V := cube z L
  have hU : IsOpenBoundedConvexDomain U := by
    dsimp only [U]
    rw [Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  have hV : IsOpenBoundedConvexDomain V := by
    dsimp only [V]
    rw [Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  have : IsFiniteMeasure (volumeMeasureOn V) := hV.isFiniteMeasure_restrict_volume
  let w := freshSolutionZeroTrace M x m g ω e
  obtain ⟨v, hval, hgrad⟩ := ZeroTraceSobolev.exists_h10Function hU w
  let a := H1Function.affineOnIsSobolevRegularDomain hV.isSobolevRegularDomain (e - s)
  let vV := v.toH1Function.restrict hV.isOpen hsub
  have hVμ : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hsub le_rfl
  have ht := (ae_eq_freshTensor_iff M x m g ω _).1 Filter.EventuallyEq.rfl e
  refine ⟨a + vV, ?_, ?_⟩
  · filter_upwards [ae_mono hVμ v.toH1Function.coeFn_toScalarL2] with y hy
    change a y + v.toH1Function y = freshSolutionFun M x m g ω e y - vecDot s y
    change v.toH1Function.toScalarL2 y = v.toH1Function y at hy
    rw [← hy, hval, freshSolutionFun]
    have ha : a y = vecDot (e - s) y := H1Function.affineOnIsSobolevRegularDomain_apply _ _ _
    rw [ha]; simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  · filter_upwards [ae_mono hVμ ht, ae_mono hVμ v.toH1Function.coeFn_gradToHilbertVectorL2,
        ae_mono hVμ (coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w))]
      with y hT hG hw
    change a.grad y + v.toH1Function.grad y = e - s + matVecMul (freshTensor M x m g ω y) e
    rw [H1Function.affineOnIsSobolevRegularDomain_grad, hT, hw, ← hgrad, hG]
    rfl

end AZCondensed.Local.Response
