module

public import AZCondensed.Frozen.Defs.threeScaleRemainderGrad
public import AZCondensed.Frozen.Defs.threeScaleRemainderFun
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Slopes.SecondRemainder.PairAlgebra

/-! The two comparison forcings and their realizations as weak solution pairs. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Decay

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

/-- The forcing `g_b[ξ]` in the parent comparison equation, Section 7.1. -/
@[expose] def parentComparisonForcing (M : ABKModel d) (m L : ℤ)
    (z : Vec d) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → Vec d :=
  let u := harmonicCubeFun M 0 m ω ξ
  fun x ↦ (u x - volumeAverage (cube z L) u) •
    skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x

/-- The forcing `g'[ξ]` in the second-remainder equation, Section 8.1. -/
@[expose] def secondRemainderForcing (M : ABKModel d) (m L c : ℤ)
    (z z' : Vec d) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → Vec d :=
  let w := twoLevelDifference M m L z ω ξ
  fun x ↦ parentComparisonForcing M m L z ω ξ x +
    (w x - volumeAverage (cube z' c) w) •
      skewFieldDiv (fun y ↦ coeffField M.nu L ω y - coeffField M.nu c ω y) x

section
variable
    (e_local_tl_equations : ∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (y z : Vec d) (j i : ℤ) (_hz : z ∈ cube y (j - 2))
      (_hgap : blockLength γ ≤ j - i) (ω : ℤ → ShellField d)
      (u : H1Function (cube y j)) (g : VectorL2 (cube y j))
      (_hu : IsDivFormWeakSolutionOn (coeffField M.nu j ω) (cube y j) u g)
      (v : H1Function (cube z i))
      (_hv : IsDivFormWeakSolutionOn (coeffField M.nu i ω) (cube z i) v 0),
      let V := cube z i
      let a := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
      let f := fun x ↦ g x + (u.toFun x - volumeAverage V u.toFun) • skewFieldDiv a x
      MemVectorL2 V (fun x ↦ g x + matVecMul (a x) (u.grad x)) ∧
      MemVectorL2 V f ∧
      ∀ φ : H10Function V,
        let L := ∫ x in V, vecDot (matVecMul (coeffField M.nu i ω x)
          (u.grad x - v.grad x)) (φ.toH1Function.grad x)
        L = -(∫ x in V, vecDot (g x + matVecMul (a x) (u.grad x))
          (φ.toH1Function.grad x)) ∧
        L = -(∫ x in V, vecDot (f x) (φ.toH1Function.grad x)))

include e_local_tl_equations

/-- The parent comparison has the paper's forcing and the difference of the
weak gradients of the two Dirichlet solutions. -/
theorem exists_parentComparison_pair_of_inputs (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (m L : ℤ) (hmL : blockLength γ ≤ m - L) (z : Vec d) (hz : z ∈ cube 0 (m - 2))
    (hW : cube z L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    let W := cube z L
    ∃ (w : H1Function W) (g : VectorL2 W),
      w.toFun =ᵐ[volume.restrict W] twoLevelDifference M m L z ω ξ ∧
      w.grad =ᵐ[volume.restrict W] (harmonicCubeGrad M 0 m ω ξ -
        harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ)) ∧
      (g : Vec d → Vec d) =ᵐ[volume.restrict W] parentComparisonForcing M m L z ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) W w g := by
  dsimp only
  obtain ⟨u, huF, huG, hu⟩ := exists_harmonicCube_pair M 0 m ω ξ
  obtain ⟨v, hvF, hvG, hv⟩ := exists_harmonicCube_pair M z L ω
    (matVecMul (freshPairMatrix M 0 z m L ω) ξ)
  let W := cube z L
  let g₀ : VectorL2 (cube (0 : Vec d) m) := 0
  have hv₀ : IsDivFormWeakSolutionOn (coeffField M.nu L ω) W v 0 := by
    intro φ
    refine (hv φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict W)] with x hx
    rw [hx, Pi.zero_apply]
  obtain ⟨_, hg, hEq⟩ := e_local_tl_equations M γ cstar hM hR 0 z m L hz hmL ω u g₀ hu v hv₀
  let w : H1Function W := (u.restrict (V := W) (Model.cube_isDomain z L).1 hW) - v
  let g := hg.toLp _
  have huW := ae_restrict_of_ae_restrict_of_subset hW huF
  have hw : w.toFun =ᵐ[volume.restrict W] twoLevelDifference M m L z ω ξ := by
    filter_upwards [huW, hvF] with x hx hy
    simp only [w, H1Function.sub_toFun, H1Function.restrict]
    rw [hx, hy, twoLevelDifference, Pi.sub_apply]
  have hgW := hg.coeFn_toLp
  have hgB : (g : Vec d → Vec d) =ᵐ[volume.restrict W] parentComparisonForcing M m L z ω ξ := by
    have hmean : volumeAverage W u.toFun = volumeAverage W (harmonicCubeFun M 0 m ω ξ) := by
      unfold volumeAverage
      rw [integral_congr_ae huW]
    have hz := ae_restrict_of_ae_restrict_of_subset hW (Lp.coeFn_zero (Vec d) 2
      (volume.restrict (cube (0 : Vec d) m)))
    refine hgW.trans ?_
    filter_upwards [huW, hz] with x hx hx₀
    change g₀ x + (u.toFun x - volumeAverage W u.toFun) • _ = _
    rw [show g₀ x = 0 from hx₀, zero_add, hx, hmean, parentComparisonForcing]
  have hwEq : IsDivFormWeakSolutionOn (coeffField M.nu L ω) W w g := by
    intro φ
    simp only [w, H1Function.sub_grad, H1Function.restrict]
    refine (hEq φ).2.trans (congrArg Neg.neg (integral_congr_ae ?_))
    exact hgW.symm.mono fun x hx ↦ congrArg (fun v ↦ vecDot v (φ.toH1Function.grad x)) hx
  refine ⟨w, g, hw, ?_, hgB, hwEq⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hW huG, hvG] with x hx hy
  simp only [w, H1Function.sub_grad, H1Function.restrict, Pi.sub_apply]
  rw [hx, hy]

/-- The second restriction represents the remainder and its gradient and uses the forcing from the
second change of cutoff. -/
theorem exists_secondRemainder_pair_of_inputs (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (m L c : ℤ) (hmL : blockLength γ ≤ m - L) (hLc : blockLength γ ≤ L - c)
    (z z' : Vec d) (hz : z ∈ cube 0 (m - 2)) (hz' : z' ∈ cube z (L - 2))
    (hW : cube z L ⊆ cube (0 : Vec d) m) (hV : cube z' c ⊆ cube z L)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let V := cube z' c
    ∃ (r : H1Function V) (g : VectorL2 V),
      r.toFun =ᵐ[volume.restrict V] threeScaleRemainderFun M m L c z z' ω ξ ∧
      r.grad =ᵐ[volume.restrict V] threeScaleRemainderGrad M m L c z z' ω ξ ∧
      (g : Vec d → Vec d) =ᵐ[volume.restrict V] secondRemainderForcing M m L c z z' ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu c ω) V r g := by
  intro V
  obtain ⟨u, g, huF, huG, gB, hweak⟩ := exists_parentComparison_pair_of_inputs
    e_local_tl_equations M γ cstar hM hR m L hmL z hz hW ω ξ
  let S := matVecMul (twoLevelSigma M m L c z z' ω) ξ
  obtain ⟨v, hvF, hvG, hv⟩ := exists_harmonicCube_pair M z' c ω S
  have hv₀ : IsDivFormWeakSolutionOn (coeffField M.nu c ω) V v 0 := by
    intro φ
    refine (hv φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V)] with x hx
    rw [hx, Pi.zero_apply]
  obtain ⟨_, hf, hEq⟩ := e_local_tl_equations M γ cstar hM hR z z' L c hz' hLc ω u g hweak v hv₀
  let r : H1Function V := (u.restrict (V := V) (Model.cube_isDomain z' c).1 hV) - v
  let f := hf.toLp _
  have huFV := ae_restrict_of_ae_restrict_of_subset hV huF
  have hrF : r.toFun =ᵐ[volume.restrict V] threeScaleRemainderFun M m L c z z' ω ξ := by
    filter_upwards [huFV, hvF] with x hx hy
    simp only [r, H1Function.sub_toFun, H1Function.restrict]
    rw [hx, hy, threeScaleRemainderFun, Pi.sub_apply]
  have hrG : r.grad =ᵐ[volume.restrict V] threeScaleRemainderGrad M m L c z z' ω ξ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hV huG, hvG] with x hx hy
    simp only [r, H1Function.sub_grad, H1Function.restrict]
    rw [hx, hy]
    rfl
  have hmean : volumeAverage V u.toFun = volumeAverage V (twoLevelDifference M m L z ω ξ) := by
    unfold volumeAverage
    rw [integral_congr_ae huFV]
  refine ⟨r, f, hrF, hrG, hf.coeFn_toLp.trans ?_, fun φ ↦ ?_⟩
  · filter_upwards [huFV, ae_restrict_of_ae_restrict_of_subset hV gB] with x hx hg
    rw [hx, hg, hmean, secondRemainderForcing]
  · simp only [r, H1Function.sub_grad, H1Function.restrict]
    refine (hEq φ).2.trans (congrArg Neg.neg (integral_congr_ae ?_))
    exact hf.coeFn_toLp.symm.mono fun x hx ↦ congrArg (fun v ↦ vecDot v (φ.toH1Function.grad x)) hx

end

end

end AZCondensed.Slopes
