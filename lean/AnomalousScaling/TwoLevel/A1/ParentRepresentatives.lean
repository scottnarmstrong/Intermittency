module

public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.BlockLinear.AffineSlope
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# Sobolev representatives for the parent and fresh potential

The weak equations and zero traces in AZ 09:390 and 09:414 are read
on ordinary (H¹) representatives of the Dirichlet solutions.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- At every environment and direction, the parent and fresh solutions have
Sobolev representatives with the weak equations and traces used in Step 1. -/
theorem exists_parentFresh_h1 (M : ABKModel d) (n L m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let x := latticePt n (0 : Fin d → ℤ)
    let U := cube x m
    ∃ (u ψ : H1Function U),
      u.toFun =ᵐ[volume.restrict U] twoU M n m ω ξ ∧
      ψ.toFun =ᵐ[volume.restrict U] (twoPsi M n L m ω ξ).toL2 ∧
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) U u 0 ∧
      IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M L • (1 : Mat d)) U ψ
        (fun p ↦ matVecMul (shellBand ω L m p) ξ) ∧
      (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U] fun p ↦ u.toFun p - vecDot ξ p) ∧
      (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
        fun p ↦ u.toFun p - vecDot ξ p - ψ.toFun p) := by
  intro x U
  let hU := cube_isDomain x m
  let hc := (isBox_cube x m).isDomain
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
  let b : CoeffField d := fun _ ↦ sigmaBar M L • (1 : Mat d)
  let hb := const_isUniformlyElliptic (Annealed.sigmaBar M L).2 U
  let A := bandData ω L m x m (memLp_two_const_cube x m ξ)
  obtain ⟨u, ⟨u₀, hu₀⟩, huv, -, hue⟩ := Weighted.exists_h1_of_isWeakSolution hc
    ((eq_solution_iff U hU a ha ξ 0 _).1 rfl)
  obtain ⟨ψ, ⟨ψ₀, hψ₀⟩, hψv, -, hψe⟩ := Weighted.exists_h1_of_isWeakSolution hc
    ((eq_solution_iff U hU b hb 0 A _).1 rfl)
  have hψv' : ψ.toFun =ᵐ[volume.restrict U] (twoPsi M n L m ω ξ).toL2 := by
    refine hψv.trans (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [vecDot_zero_left, zero_add]
    rfl
  have hue' : IsDivFormWeakSolutionOn a U u 0 := by
    intro v
    refine (hue v).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with p hp
    rw [hp]
  have hψe' : IsDivFormWeakSolutionOn b U ψ (fun p ↦ matVecMul (shellBand ω L m p) ξ) := by
    intro v
    refine (hψe v).trans (congrArg Neg.neg (integral_congr_ae ?_))
    have hA : (A : Vec d → Vec d) =ᵐ[volume.restrict U] fun p ↦ matVecMul (shellBand ω L m p) ξ :=
      MemLp.coeFn_toLp _
    filter_upwards [hA] with p hp
    rw [hp]
  refine ⟨u, ψ, huv, hψv', hue', hψe', ⟨u₀, ?_⟩, ⟨u₀ - ψ₀, ?_⟩⟩
  · exact Filter.Eventually.of_forall fun p ↦ by
      change _ = u.toFun p - vecDot ξ p
      rw [congrFun hu₀ p, add_sub_cancel_left]
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    change u₀.toFun p + -1 * ψ₀.toFun p = u.toFun p - vecDot ξ p - ψ.toFun p
    rw [congrFun hu₀ p, congrFun hψ₀ p, vecDot_zero_left, zero_add, add_sub_cancel_left]
    ring

omit [NeZero d] in
/-- The parent fit error is bounded by the nonlinear slope and the fresh fit error. -/
theorem parentFit_sub_fresh_le {U : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {f ψ F : ScalarL2 U} (h : F = f - ψ) (t : Vec d) :
    Book.Ch02.vecNorm (affineSlope U hU f - t) ≤
      Book.Ch02.vecNorm (affineSlope U hU F) + Book.Ch02.vecNorm (affineSlope U hU ψ - t) := by
  have hF : f = (1 : ℝ) • F + ψ := by rw [h, one_smul, sub_add_cancel]
  have he : affineSlope U hU f = affineSlope U hU F + affineSlope U hU ψ := by
    rw [hF, Model.affineSlope_smul_add, one_smul]
  rw [he, add_sub_assoc]
  exact chain_vecNorm_add_le _ _

end AnomalousScaling.TwoLevel
