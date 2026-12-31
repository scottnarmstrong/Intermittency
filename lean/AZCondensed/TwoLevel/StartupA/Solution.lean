module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.normalizedSize
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Model.Series.Realization
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue

/-! # The Sobolev realization and zero forcing in the startup estimates -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.Schauder
open scoped ENNReal

namespace AZCondensed.Startup

variable {d : ℕ}

/-- The Sobolev realization of the affine Dirichlet solution, and its weak equation with zero
forcing. -/
theorem startup_harmonic_h1 (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (cube z m),
      u.toFun =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω ξ ∧
      u.grad =ᵐ[volume.restrict (cube z m)] harmonicCubeGrad M z m ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u (0 : Vec d → Vec d) := by
  let := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  let w := solutionZeroTrace U hU a ha ξ 0
  obtain ⟨ψ, hψ, hψgrad⟩ := Model.exists_h10Function_of_isOpen hU.1 w
  let u := Model.dirichletAffine hU ξ + ψ.toH1Function
  have hfun : u.toFun =ᵐ[volume.restrict U] harmonicCubeFun M z m ω ξ := by
    filter_upwards [ψ.toH1Function.coeFn_toScalarL2] with x hx
    change (Model.dirichletAffine hU ξ).toFun x + ψ.toH1Function.toFun x =
      vecDot ξ x + ZeroTraceSobolev.toL2 w x
    rw [← hψ, hx]
    simp [Model.dirichletAffine, vecDot]
  have hgrad : u.grad =ᵐ[volume.restrict U] harmonicCubeGrad M z m ω ξ := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2,
      ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    change (Model.dirichletAffine hU ξ).grad x + ψ.toH1Function.grad x =
      ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x
    rw [← hψgrad, h₁, h₂]
    simp [Model.dirichletAffine]
    rfl
  refine ⟨u, hfun, hgrad, fun φ ↦ ?_⟩
  have he := (eq_solution_iff U hU a ha ξ 0 w).1 rfl (ZeroTraceSobolev.ofH10Function φ)
  rw [ZeroTraceSobolev.gradient_ofH10Function] at he
  have htest : (fun x ↦ hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x)
      =ᵐ[volume.restrict U] φ.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
      φ.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  refine (integral_congr_ae ?_).trans (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hgrad, htest] with x hx ht
    rw [hx, ht]
    rfl
  · filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U), htest] with x hx ht
    rw [hx, ht]

/-- The Hölder forcing contribution vanishes for the zero vector in `L²`. -/
theorem startup_sizeDelta_zero (M : ABKModel d) (i : ℤ) (U : Set (Vec d)) :
    sizeDelta M i U (0 : VectorL2 U) = 0 := by
  have hz : holderHalfSeminorm U (0 : VectorL2 U) = 0 := by
    unfold holderHalfSeminorm
    apply le_antisymm _ bot_le
    refine (iInf_le _ (0 : Vec d → Vec d)).trans ((iInf_le _
      (Lp.coeFn_zero (Vec d) 2 (volume.restrict U)).symm).trans ?_)
    have hnorm : Book.Ch02.vecNorm (0 : Vec d) = 0 := norm_zero (E := EuclideanSpace ℝ (Fin d))
    simp [hnorm]
  rw [sizeDelta, hz, mul_zero]

/-- Oscillation depends only on the almost-everywhere class on the cube. -/
theorem startup_oscillation_congr {W : Set (Vec d)} (i : ℤ) {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict W] g) :
    oscillationScaled i W f = oscillationScaled i W g := by
  unfold oscillationScaled volumeAverage
  rw [integral_congr_ae h]
  congr 1
  apply normalizedL2On_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

end AZCondensed.Startup
