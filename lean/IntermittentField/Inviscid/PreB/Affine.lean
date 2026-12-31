module

public import IntermittentField.Inviscid.Bridge.Continuity
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import SpontaneousStochasticity.CutoffRegularity.EquationData
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Frozen.eq_solution_iff

/-! # The affine datum in the finite-cutoff estimates -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace IntermittentField

/-- An affine Dirichlet solution and its datum in the Sobolev carriers of the
finite-cutoff estimates, with the values and gradients identified almost everywhere. -/
theorem ivpre_affineDirichlet {d : ℕ} [NeZero d] (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let D := openCubeSet (originCube d 0)
    let Q := cube (0 : Vec d) 0
    let a := coeffField ν.1 0 ω
    let ha := coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1
    ∃ (u h : H1Function D),
      IsDirichletSolutionOn a (originCube d 0) u h 0 ∧
      (∀ x, h.toFun x = vecDot ξ x) ∧ (∀ x, h.grad x = ξ) ∧
      HasGradientOn D h.toFun h.grad ∧
      u.toFun =ᵐ[volume.restrict D] TwoLevel.solutionFun Q (cube_isDomain 0 0) a ha ξ 0 ∧
      u.grad =ᵐ[volume.restrict D] solutionGrad Q (cube_isDomain 0 0) a ha ξ 0 := by
  dsimp only
  have hc := cube_zero_eq (d := d) 0
  let a := coeffField ν.1 0 ω
  let D := openCubeSet (originCube d 0)
  let hDom := isOpenBoundedConvexDomain_openCubeSet (originCube d 0)
  let hQ := cube_isDomain (0 : Vec d) 0
  let ha := coeffField_isUniformlyElliptic ν.2 0 ω hQ.2.1
  let ht : IsOpen D ∧ Bornology.IsBounded D ∧ D.Nonempty := by rw [show D = cube (0 : Vec d) 0 from hc.symm]; exact hQ
  let hb : IsUniformlyElliptic D a := by rw [show D = cube (0 : Vec d) 0 from hc.symm]; exact ha
  have transport {U V : Set (Vec d)} (he : U = V)
      (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
      (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
      (h₁ : IsUniformlyElliptic U a) (h₂ : IsUniformlyElliptic V a) :
      TwoLevel.solutionFun U hU a h₁ ξ 0 = TwoLevel.solutionFun V hV a h₂ ξ 0 ∧
        solutionGrad U hU a h₁ ξ 0 = solutionGrad V hV a h₂ ξ 0 := by
    subst V
    exact ⟨rfl, rfl⟩
  obtain ⟨hval, hgrad⟩ := transport hc hQ ht ha hb
  rw [hval, hgrad]
  obtain ⟨v, ⟨w, hw⟩, hv, hvg, heq⟩ := Weighted.exists_h1_of_isWeakSolution hDom
    ((eq_solution_iff D ht a hb ξ 0 _).1 rfl)
  let h := H1Function.affineOnIsSobolevRegularDomain hDom.isSobolevRegularDomain ξ
  have hf (x : Vec d) : h.toFun x = vecDot ξ x :=
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ x
  have hg (x : Vec d) : h.grad x = ξ :=
    H1Function.affineOnIsSobolevRegularDomain_grad _ _ x
  let u := h + w.toH1Function
  have hu : u.toFun = v.toFun := by
    funext x
    rw [H1Function.add_toFun, hw]
    exact congrArg (· + w.toH1Function.toFun x) (hf x)
  have hueq : u.grad =ᵐ[volume.restrict D] v.grad :=
    Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hDom.isOpen (.of_forall (congrFun hu))
  have huval : u.toFun =ᵐ[volume.restrict D] v.toFun := .of_forall (congrFun hu)
  refine ⟨u, h, ⟨⟨w, congrFun (H1Function.add_toFun ..), congrFun (H1Function.add_grad ..)⟩, ?_⟩, hf, hg, ?_,
    huval.trans hv, hueq.trans hvg⟩
  · intro φ
    refine (integral_congr_ae ?_).trans ((heq φ).trans (congrArg Neg.neg ?_))
    · filter_upwards [hueq] with x hx
      rw [hx]
    · refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict D)] with x hx
      rw [hx]
  · intro x _
    rw [hg, show h.toFun = (slopeCLM ξ : Vec d → ℝ) from funext fun y ↦
      (hf y).trans (slopeCLM_apply ξ y).symm]
    exact (slopeCLM ξ).hasFDerivAt.hasFDerivWithinAt

end IntermittentField
