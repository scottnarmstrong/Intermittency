module

public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Geometry.ConvexDomain
public import Homogenization.Sobolev.L2Ambient
import Homogenization.Sobolev.Foundations.H10Graph
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Scalar right-hand sides for Dirichlet duality

The closed zero-trace graph identifies with its range under the gradient
projection by Poincaré. Riesz representation on that range gives an admissible
dual test for a scalar (L^2) forcing.
-/

public section

open MeasureTheory Homogenization
open scoped InnerProductSpace

namespace AnomalousScaling.Block.Potential

/-- Existence of a zero-trace test solving the scalar Dirichlet Poisson equation
on a bounded open convex domain. -/
theorem exists_h10_scalar_poisson {d : ℕ} [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {f : Vec d → ℝ} (hf : MemScalarL2 U f) :
    ∃ φ : H10Function U, ∀ w : H10Function U,
      (∫ x in U, vecDot (φ.toH1Function.grad x) (w.toH1Function.grad x)) =
        ∫ x in U, f x * w.toH1Function x := by
  let G := H10GraphClosed.gradientCLM (U := U)
  have hclosed : IsClosed (G.range : Set (HilbertVectorL2 U)) :=
    H10GraphClosed.isClosed_range_gradientCLM hU
  let : CompleteSpace G.range := hclosed.completeSpace_coe
  obtain ⟨_, hG⟩ := H10GraphClosed.exists_antilipschitzWith_gradientCLM hU
  let e := ContinuousLinearEquiv.ofBijective G.rangeRestrict
    (LinearMap.ker_eq_bot.mpr fun _ _ h => hG.injective (congrArg Subtype.val h))
    (LinearMap.range_eq_top.mpr fun y => by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩)
  let F : G.range →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (ScalarL2 U) (Homogenization.toScalarL2 hf)).comp
      (H10GraphClosed.valueCLM.comp e.symm.toContinuousLinearMap)
  let p := (InnerProductSpace.toDual ℝ G.range).symm F
  let z := e.symm p
  obtain ⟨φ, _, hφgrad⟩ := exists_h10Function_of_mem_h10GraphClosedSubmodule hU z.property
  refine ⟨φ, fun w => ?_⟩
  let zw : H10GraphClosedSpace U :=
    ⟨(w.toH1Function.toScalarL2, w.toH1Function.gradToHilbertVectorL2),
      Submodule.le_topologicalClosure _ (h10_pair_mem_h10GraphSubmodule w)⟩
  have hez : (p : HilbertVectorL2 U) = z.val.2 :=
    congrArg Subtype.val (e.apply_symm_apply p).symm
  have hpair : ⟪p, e zw⟫_ℝ = F (e zw) := InnerProductSpace.toDual_symm_apply
  change ⟪(p : HilbertVectorL2 U), w.toH1Function.gradToHilbertVectorL2⟫_ℝ = _ at hpair
  rw [hez, ← hφgrad] at hpair
  have hF : F (e zw) = ⟪Homogenization.toScalarL2 hf, w.toH1Function.toScalarL2⟫_ℝ := by
    change ⟪Homogenization.toScalarL2 hf, (e.symm (e zw)).val.1⟫_ℝ = _
    rw [e.symm_apply_apply]
  rw [hF] at hpair
  have hgrad := inner_toHilbertVectorL2OfVecField_eq_integral
    φ.toH1Function.grad_memVectorL2 w.toH1Function.grad_memVectorL2
  change ⟪φ.toH1Function.gradToHilbertVectorL2,
    w.toH1Function.gradToHilbertVectorL2⟫_ℝ = _ at hgrad
  rw [hgrad] at hpair
  rw [scalarInner_eq_integral] at hpair
  refine hpair.trans (integral_congr_ae ?_)
  filter_upwards [Homogenization.coeFn_toScalarL2 hf,
    H1Function.coeFn_toScalarL2 w.toH1Function] with x hx hw
  rw [hx, hw]

end AnomalousScaling.Block.Potential
