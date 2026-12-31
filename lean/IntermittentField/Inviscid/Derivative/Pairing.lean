module

public import IntermittentField.Inviscid.Derivative.HasDeriv
public import IntermittentField.Inviscid.PreA.Adjoint
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution

/-! # (e.inv.derivative): `∫_D g u̇^t dx = -∫_D ∇v^t_g · ∇u^t dx` (07:74)

Test the equation of `u̇^t` (`ivderiv_weak`) with `v^t_g` and the equation of the adjoint solution
`v^t_g = ivpre_adj` (`ivpre_adj_weak`) with `u̇^t`. -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form

namespace IntermittentField

variable {d : ℕ}

private theorem ivderiv_isOpenBoundedConvex [NeZero d] :
    IsOpenBoundedConvexDomain (cube (0 : Vec d) 0) := by
  rw [← compare_rotCube_one]
  exact isOpenBoundedConvexDomain_rotCube (one_mem _) 0 0

/-- The `L²` gradient field of an `H¹` function has its gradient as a representative. -/
theorem ivderiv_grad_ae {W : Set (Vec d)} (z : H1Function W) :
    hilbertVectorL2ToVectorL2 z.gradToHilbertVectorL2 =ᵐ[volume.restrict W] z.grad := by
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 z.gradToHilbertVectorL2,
    z.coeFn_gradToHilbertVectorL2] with x hx hx'
  rw [hx, hx']
  rfl

/-- (e.inv.derivative): for `g ∈ L^∞(D)`, with `v^t_g` the adjoint solution,
`∫_D g u̇^t = -∫_D ∇v^t_g · ∇u^t`. -/
theorem ivderiv_pairing [NeZero d] (hd : 2 ≤ d) (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t)
    (g : Vec d → ℝ) (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))) :
    (∫ x in cube (0 : Vec d) 0, g x * ZeroTraceSobolev.toL2 (ivderiv_dot e ω t) x) =
      -∫ x in cube (0 : Vec d) 0, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
        (ivpre_adj hd ⟨t, ht⟩ ω g hg)) x) (hilbertVectorL2ToVectorL2 (ivderiv_grad e ω t) x) := by
  obtain ⟨v, hv, hweak⟩ := ivpre_adj_weak hd ⟨t, ht⟩ ω g hg
  obtain ⟨φ, hφ1, hφ2⟩ := ZeroTraceSobolev.exists_h10Function ivderiv_isOpenBoundedConvex
    (ivderiv_dot e ω t)
  have h1 := hweak φ
  have h2 := ivderiv_weak e ω ht (ivpre_adj hd ⟨t, ht⟩ ω g hg)
  have e1 : (∫ x in cube (0 : Vec d) 0, g x * ZeroTraceSobolev.toL2 (ivderiv_dot e ω t) x) =
      ∫ x in cube (0 : Vec d) 0, g x * φ.toH1Function.toFun x := by
    refine integral_congr_ae ?_
    filter_upwards [φ.toH1Function.coeFn_toScalarL2] with x hx
    rw [← hx, hφ1]
  have e2 : (∫ x in cube (0 : Vec d) 0, vecDot (matVecMul (adjointCoeffField
      (coeffField t 0 ω).toFun x) (v.toH1Function.grad x)) (φ.toH1Function.grad x)) =
      ∫ x in cube (0 : Vec d) 0, vecDot (matVecMul (coeffField t 0 ω x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ivderiv_dot e ω t)) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ivpre_adj hd ⟨t, ht⟩ ω g hg)) x) := by
    refine integral_congr_ae ?_
    have hv' : ZeroTraceSobolev.gradient (ivpre_adj hd ⟨t, ht⟩ ω g hg) =
        v.toH1Function.gradToHilbertVectorL2 := by
      rw [← hv, ZeroTraceSobolev.gradient_ofH10Function]
    rw [← hφ2, hv']
    filter_upwards [ivderiv_grad_ae v.toH1Function, ivderiv_grad_ae φ.toH1Function] with x hx hy
    rw [hx, hy]
    change vecDot (matVecMul (matTranspose ((coeffField t 0 ω).toFun x)) (v.grad x)) (φ.grad x) = _
    rw [vecDot_comm, vecDot_matVecMul_transpose]
  rw [e1, ← h1, e2, h2, neg_inj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ vecDot_comm _ _)

end IntermittentField
