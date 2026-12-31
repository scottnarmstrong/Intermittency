module

public import IntermittentField.Inviscid.PreB.Affine
public import IntermittentField.Inviscid.Coarse.Defs
import IntermittentField.Inviscid.PreA.Sup
import AnomalousScaling.Prelim.HomogDet.Transport

/-!
# The affine Dirichlet solution on the unit cube `□_0 = D`

`sections/07-inviscid.tex:152-157`. `ivpre_affineDirichlet` produces the affine solution
`u = ℓ_ξ + w`, `w ∈ H¹₀`, on `H1Function (openCubeSet (originCube d 0))`; the coarse bound
`ivcoarse_bound` lives on `H1Function (cube 0 0)`. We transport the solution along
`cube 0 0 = openCubeSet (originCube d 0)` and keep the zero-trace part `w` as an `H10Function`.
-/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support

namespace IntermittentField

variable {d : ℕ}

/-- Transport of the weak-solution property along an equality of domains. -/
private theorem ivneg_isDivFormWeakSolutionOn_cast {U V : Set (Vec d)} (e : U = V) {a : CoeffField d}
    {u : H1Function U} {g : Vec d → Vec d} (h : IsDivFormWeakSolutionOn a U u g) :
    IsDivFormWeakSolutionOn a V (castH1 e u) g := by
  subst e; exact h

/-- **The affine solution on `D = □_0`** (07:157): `u^ν_0[ξ] = ℓ_ξ + w` with `w ∈ H¹₀(D)`, as an
`H1Function (cube 0 0)` weak solution of `-∇·a_0∇u = 0`, with `u` and `∇u` a.e. the AZ solution
`solutionFun`, `solutionGrad`. -/
theorem ivneg_affine_solution [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ (u : H1Function (cube (0 : Vec d) 0)) (w : H10Function (cube (0 : Vec d) 0)),
      IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0 ∧
      (∀ x, u.toFun x = vecDot ξ x + w.toH1Function.toFun x) ∧
      (∀ x, u.grad x = ξ + w.toH1Function.grad x) ∧
      u.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 ∧
      u.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 := by
  obtain ⟨u, h, ⟨⟨w, hwf, hwg⟩, hu⟩, hhf, hhg, -, hf, hg⟩ := ivpre_affineDirichlet ν ω ξ
  have hc : openCubeSet (originCube d 0) = cube (0 : Vec d) 0 := (cube_zero_eq 0).symm
  refine ⟨castH1 hc u, castH10 hc w, ivneg_isDivFormWeakSolutionOn_cast hc hu, fun x ↦ ?_,
    fun x ↦ ?_, ?_, ?_⟩
  · simp only [castH1_toFun, castH10_toFun, hwf, hhf]
  · simp only [castH1_grad, castH10_grad, hwg, hhg]
  · rw [show volume.restrict (cube (0 : Vec d) 0) = volume.restrict (openCubeSet (originCube d 0)) by
      rw [hc]]
    exact (Filter.EventuallyEq.of_eq (funext fun x ↦ castH1_toFun hc u x)).trans hf
  · rw [show volume.restrict (cube (0 : Vec d) 0) = volume.restrict (openCubeSet (originCube d 0)) by
      rw [hc]]
    exact (Filter.EventuallyEq.of_eq (funext fun x ↦ castH1_grad hc u x)).trans hg

end IntermittentField
