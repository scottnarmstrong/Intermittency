module

public import AZCondensed.Frozen.Defs.solutionFun
public import AZCondensed.Frozen.Defs.solutionGrad
public import Homogenization.Geometry.Translation
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Realization
import Homogenization.Sobolev.H1.Translation

/-! # Translation of homogeneous affine Dirichlet solutions -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem affine_shift_gradient_rep {U : Set (Vec d)} (u : H10Function U) :
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function u))
      =ᵐ[volume.restrict U] u.toH1Function.grad := by
  rw [ZeroTraceSobolev.gradient_ofH10Function]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
    u.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
  rw [hx, hy]
  rfl

private theorem affine_shift_zero_forcing {U : Set (Vec d)} (G : Vec d → Vec d) :
    (∫ x in U, vecDot ((0 : VectorL2 U) x) (G x)) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
  rw [hx]
  exact vecDot_zero_left _

/-- The value and gradient of the affine Dirichlet solution under a
translation. The additive constant in the value comes from the trace. -/
theorem affine_solution_translate [NeZero d] {U V : Set (Vec d)} (y : Vec d)
    (hUV : V = translateSet y U)
    (hU : IsOpen U ∧ Bornology.IsBounded U)
    (hV : IsOpen V ∧ Bornology.IsBounded V)
    (a : CoeffField d) (ha : IsUniformlyElliptic V a)
    (hb : IsUniformlyElliptic U (fun x ↦ a (x + y))) (ξ : Vec d) :
    let b := fun x ↦ a (x + y)
    (fun x ↦ solutionFun V hV a ha ξ 0 (x + y))
      =ᵐ[volume.restrict U] (fun x ↦ solutionFun U hU b hb ξ 0 x + vecDot ξ y) ∧
    (fun x ↦ solutionGrad V hV a ha ξ 0 (x + y))
      =ᵐ[volume.restrict U] solutionGrad U hU b hb ξ 0 := by
  intro b
  subst V
  let V := translateSet y U
  let w := solutionZeroTrace V hV a ha ξ 0
  have hw := (eq_solution_iff V hV a ha ξ 0 w).1 rfl
  obtain ⟨ψ, hψ, hψg⟩ := Model.exists_h10Function_of_isOpen hV.1 w
  let v := ψ.untranslate y
  let w' := ZeroTraceSobolev.ofH10Function v
  let mp := measurePreserving_addRight_restrict_translateSet y U
  have hψgrad : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)
      =ᵐ[volume.restrict V] ψ.toH1Function.grad := by
    rw [← hψg, ← ZeroTraceSobolev.gradient_ofH10Function]
    exact affine_shift_gradient_rep ψ
  have hg : (fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (x + y))
      =ᵐ[volume.restrict U] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') := by
    filter_upwards [mp.quasiMeasurePreserving.ae hψgrad, affine_shift_gradient_rep v]
      with x hx hy
    exact hx.trans hy.symm
  have hsol : IsWeakSolution U b ξ 0 w' := by
    intro φ
    obtain ⟨θ, _, hθ⟩ := Model.exists_h10Function_of_isOpen hU.1 φ
    let φ' := ZeroTraceSobolev.ofH10Function (θ.translate y)
    have hθg : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
        =ᵐ[volume.restrict U] θ.toH1Function.grad := by
      rw [← hθ, ← ZeroTraceSobolev.gradient_ofH10Function]
      exact affine_shift_gradient_rep θ
    have htest : (fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ') (x + y))
        =ᵐ[volume.restrict U] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) := by
      filter_upwards [mp.quasiMeasurePreserving.ae (affine_shift_gradient_rep (θ.translate y)), hθg]
        with x hx ht
      rw [ht, hx, H10Function.translate_toH1Function, H1Function.translate_grad, add_sub_cancel_right]
    have h := hw φ'
    rw [affine_shift_zero_forcing, neg_zero] at h ⊢
    rw [← setIntegral_comp_addRight_translateSet] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hg, htest] with x hx ht
    dsimp only [b]
    rw [hx, ht]
  have hs := (eq_solution_iff U hU b hb ξ 0 w').2 hsol
  constructor
  · have hψval : (ZeroTraceSobolev.toL2 w : Vec d → ℝ)
        =ᵐ[volume.restrict V] ψ.toH1Function.toFun := by
      rw [← hψ]
      exact ψ.toH1Function.coeFn_toScalarL2
    have hvval : (ZeroTraceSobolev.toL2 w' : Vec d → ℝ)
        =ᵐ[volume.restrict U] v.toH1Function.toFun := by
      rw [ZeroTraceSobolev.toL2_ofH10Function]
      exact v.toH1Function.coeFn_toScalarL2
    filter_upwards [mp.quasiMeasurePreserving.ae hψval, hvval] with x hx hv
    change vecDot ξ (x + y) + ZeroTraceSobolev.toL2 w (x + y) =
      vecDot ξ x + ZeroTraceSobolev.toL2 (solutionZeroTrace U hU b hb ξ 0) x + vecDot ξ y
    rw [← hs, hv, hx]
    change vecDot ξ (x + y) + ψ.toH1Function.toFun (x + y) =
      vecDot ξ x + ψ.toH1Function.toFun (x + y) + vecDot ξ y
    have hadd : vecDot ξ (x + y) = vecDot ξ x + vecDot ξ y := dotProduct_add ξ x y
    rw [hadd]
    ring
  · filter_upwards [hg] with x hx
    change ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (x + y) =
      ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (solutionZeroTrace U hU b hb ξ 0)) x
    rw [← hs, hx]

end AZCondensed.Maximal
