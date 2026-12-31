module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Frozen.continuousSolution_eq
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.Model.BlockLinear.Linearity
import IntermittentField.Exponents.Oscillation.Sum.Linear

/-! # `ξ ↦ u_m[ξ]` is linear (`sections/05-peclet.tex:122`)

The continuous representative `continuousSolution M m ξ ω` is linear in the slope `ξ`: both sides of
`u[aξ + bη] = a u[ξ] + b u[η]` are continuous, equal `ℓ_{aξ+bη}` off `□_m` and agree a.e. with the
solution. Hence `u[ξ] = ∑ₖ ξₖ u[eₖ]`, which reduces the direction `ξ` to finitely many directions. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField DivergenceFormProcess.Form

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem lifaces_solutionFun_add [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (c : ℝ) (ξ η : Vec d) :
    TwoLevel.solutionFun U hU a ha (c • ξ + η) 0 =ᵐ[volume.restrict U]
      fun x ↦ c * TwoLevel.solutionFun U hU a ha ξ 0 x + TwoLevel.solutionFun U hU a ha η 0 x := by
  have h := Model.solutionZeroTrace_smul_add hU ha c ξ η 0 0
  simp only [smul_zero, add_zero] at h
  unfold TwoLevel.solutionFun
  rw [h, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (c • ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha ξ 0))
    (ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha η 0)),
    Lp.coeFn_smul c (ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha ξ 0))] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, vecDot_add_left, vecDot_smul_left]
  ring

/-- `u_m[aξ + bη] = a u_m[ξ] + b u_m[η]` for the continuous representatives. -/
theorem lifaces_cs_linear [NeZero d] (M : ABKModel d) (m : ℤ) (ω : ℤ → ShellField d) (a b : ℝ)
    (ξ η : Vec d) :
    continuousSolution M m (a • ξ + b • η) ω =
      a • continuousSolution M m ξ ω + b • continuousSolution M m η ω := by
  obtain ⟨u, hu⟩ := (existsUnique_isContinuousRep_cube M m 0 m ξ ω).exists
  obtain ⟨v, hv⟩ := (existsUnique_isContinuousRep_cube M m 0 m η ω).exists
  rw [continuousSolution_eq M hu, continuousSolution_eq M hv]
  refine continuousSolution_eq M ⟨?_, fun x hx ↦ ?_, ?_⟩
  · exact (continuous_const.smul hu.1).add (continuous_const.smul hv.1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu.2.1 x hx, hv.2.1 x hx, vecDot_add_left,
      vecDot_smul_left]
  · have h1 := lifaces_solutionFun_add (cube_isDomain (0 : Vec d) m)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) a ξ (b • η)
    have h2 := TwoLevel.twoRem_solutionFun_smul (0 : Vec d) m (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) b η
    filter_upwards [h1, h2, hu.2.2, hv.2.2] with x e1 e2 e3 e4
    rw [e1, e2, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, e3, e4]

/-- `u_m[ξ] = ∑ₖ ξₖ u_m[eₖ]`. -/
theorem lifaces_cs_sum [NeZero d] (M : ABKModel d) (m : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    continuousSolution M m ξ ω = fun x ↦ ∑ k, ξ k * continuousSolution M m (Pi.single k 1) ω x :=
  exosc_linear_sum (U := fun ξ ↦ continuousSolution M m ξ ω)
    (fun a b ξ η ↦ lifaces_cs_linear M m ω a b ξ η) ξ

end LagrangianIntermittency
