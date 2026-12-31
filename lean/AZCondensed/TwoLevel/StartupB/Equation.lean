module

public import AZCondensed.Frozen.Defs.threeScaleRemainderGrad
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.H1.Algebra.H1Function

/-! # The weak equation for the three-scale remainder -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form DivergenceFormProcess.Decay
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise

namespace AZCondensed.TwoLevel

variable {d : ℕ}

/-- Realize the Dirichlet function and gradient by a single Sobolev solution. -/
theorem startup_h1_cube (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (cube z m),
      u.toFun =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω ξ ∧
      u.grad =ᵐ[volume.restrict (cube z m)] harmonicCubeGrad M z m ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 ∧
      MemH10 (cube z m) (fun x ↦ u x - vecDot ξ x) := by
  have := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U := ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  have hdom : IsOpenBoundedConvexDomain U := by
    change IsOpenBoundedConvexDomain (cube z m)
    rw [Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn U) := hdom.isFiniteMeasure_restrict_volume
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  let w := solutionZeroTrace U hU a ha ξ 0
  have hw := (eq_solution_iff U hU a ha ξ 0 w).1 rfl
  obtain ⟨ψ, hψf, hψg⟩ := w.exists_h10Function hdom
  let ell := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ
  let u := ell + ψ.toH1Function
  have hfun : u.toFun =ᵐ[volume.restrict U] harmonicCubeFun M z m ω ξ := by
    change u.toFun =ᵐ[volume.restrict U] (fun x ↦ vecDot ξ x + ZeroTraceSobolev.toL2 w x)
    rw [← hψf]
    filter_upwards [ψ.toH1Function.coeFn_toScalarL2] with x hx
    change ell.toFun x + ψ.toH1Function.toFun x = _
    dsimp only [ell]
    rw [H1Function.affineOnIsSobolevRegularDomain_apply, hx]
    rfl
  have hgrad : u.grad =ᵐ[volume.restrict U] harmonicCubeGrad M z m ω ξ := by
    change u.grad =ᵐ[volume.restrict U] (fun x ↦ ξ +
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x)
    rw [← hψg]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2,
      ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    change ell.grad x + ψ.toH1Function.grad x = _
    dsimp only [ell]
    rw [H1Function.affineOnIsSobolevRegularDomain_grad, hx, hy]
    exact congrArg (ξ + ·) (HilbertVec.toVec_ofVec _).symm
  refine ⟨u, hfun, hgrad, ?_, ?_⟩
  · intro φ
    have he := hw (ZeroTraceSobolev.ofH10Function φ)
    rw [ZeroTraceSobolev.gradient_ofH10Function] at he
    have hφ : hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 =ᵐ[
        volume.restrict U] φ.toH1Function.grad := by
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
        φ.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
      rw [hx, hy]
      exact HilbertVec.toVec_ofVec _
    have hzero := Lp.coeFn_zero (Vec d) 2 (volume.restrict U)
    refine (integral_congr_ae ?_).trans (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [hgrad, hφ] with x hx hy
      change vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) =
        vecDot (matVecMul (a x) (harmonicCubeGrad M z m ω ξ x))
          (hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x)
      rw [hx, hy]
    · filter_upwards [hzero] with x hx
      change vecDot ((0 : VectorL2 U) x) _ = vecDot ((0 : Vec d → Vec d) x) _
      rw [hx]
      exact (zero_dotProduct _).trans (zero_dotProduct _).symm
  · refine ⟨ψ, funext fun x ↦ ?_⟩
    change ψ.toH1Function.toFun x = (ell.toFun x + ψ.toH1Function.toFun x) - vecDot ξ x
    dsimp only [ell]
    rw [H1Function.affineOnIsSobolevRegularDomain_apply]
    change _ = vecDot ξ x + _ - vecDot ξ x
    ring

/-- A smaller cube centred in the inner third of the outer cube stays inside it. -/
theorem startup_restriction_cube {x z : Vec d} {j i : ℤ}
    (hz : z ∈ cube x (j - 2)) (hi : i < j) : cube z i ⊆ cube x j := by
  rw [Prelim.mem_cube_iff_coord] at hz
  have hlarge : (3 : ℝ) ^ j = 9 * (3 : ℝ) ^ (j - 2) := by
    rw [show j = 2 + (j - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hsmall : (3 : ℝ) ^ i ≤ 3 * (3 : ℝ) ^ (j - 2) := calc
    _ ≤ (3 : ℝ) ^ (j - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = _ := by
      rw [show j - 1 = 1 + (j - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  intro y hy
  rw [Prelim.mem_cube_iff_coord] at hy ⊢
  intro l
  have ht := abs_sub_le (y l) (z l) (x l)
  have hp : (0 : ℝ) < 3 ^ (j - 2) := by positivity
  linarith only [ht, hy l, hz l, hsmall, hlarge, hp]

/-- Equation (8.5). The remainder has forcing from the two changes of cutoff, with each drift
multiplied by the solution difference centered on its restriction cube. -/
theorem three_scale_remainder_weak_equation_of_inputs
    (e_local_tl_equations :
      let restrictionForcing (M : ABKModel d) (i j : ℤ) (V : Set (Vec d))
          (ω : ℤ → ShellField d) (u : Vec d → ℝ) (g : Vec d → Vec d) : Vec d → Vec d :=
        fun x ↦ g x + (u x - volumeAverage V u) •
          skewFieldDiv (fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x) x
      ∀ (M : ABKModel d) (γ cstar : ℝ)
        (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
        (y z : Vec d) (j i : ℤ) (_hz : z ∈ cube y (j - 2))
        (_hgap : blockLength γ ≤ j - i) (ω : ℤ → ShellField d)
        (u : H1Function (cube y j)) (g : VectorL2 (cube y j))
        (_hu : IsDivFormWeakSolutionOn (coeffField M.nu j ω) (cube y j) u g)
        (v : H1Function (cube z i))
        (_hv : IsDivFormWeakSolutionOn (coeffField M.nu i ω) (cube z i) v 0),
        let V := cube z i
        let a := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
        MemVectorL2 V (fun x ↦ g x + matVecMul (a x) (u.grad x)) ∧
        MemVectorL2 V (restrictionForcing M i j V ω u.toFun g) ∧
        ∀ φ : H10Function V,
          let L := ∫ x in V, vecDot (matVecMul (coeffField M.nu i ω x)
            (u.grad x - v.grad x)) (φ.toH1Function.grad x)
          L = -(∫ x in V, vecDot (g x + matVecMul (a x) (u.grad x))
              (φ.toH1Function.grad x)) ∧
          L = -(∫ x in V, vecDot (restrictionForcing M i j V ω u.toFun g x)
              (φ.toH1Function.grad x)))
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (m L c : ℤ) (hh : 1 ≤ blockLength γ)
    (hML : blockLength γ ≤ m - L) (hLc : blockLength γ ≤ L - c)
    (z z' : Vec d) (hz : z ∈ cube 0 (m - 2)) (hz' : z' ∈ cube z (L - 2))
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let V := cube z' c
    let W := cube z L
    let u := harmonicCubeFun M 0 m ω ξ
    let w := twoLevelDifference M m L z ω ξ
    let gb (x : Vec d) := (u x - volumeAverage W u) •
      skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x
    let g' (x : Vec d) := gb x + (w x - volumeAverage V w) •
      skewFieldDiv (fun y ↦ coeffField M.nu L ω y - coeffField M.nu c ω y) x
    ∀ φ : H10Function V,
      (∫ x in V, vecDot (matVecMul (coeffField M.nu c ω x)
        (threeScaleRemainderGrad M m L c z z' ω ξ x)) (φ.toH1Function.grad x)) =
      -(∫ x in V, vecDot (g' x) (φ.toH1Function.grad x)) := by
  intro V W u w gb g' φ
  have hWV : V ⊆ W := startup_restriction_cube hz' (by omega)
  have hWM : W ⊆ cube 0 m := startup_restriction_cube hz (by omega)
  obtain ⟨u₁, hu₁, du₁, eq₁, _⟩ := startup_h1_cube M 0 m ω ξ
  obtain ⟨u₂, hu₂, du₂, eq₂, _⟩ := startup_h1_cube M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ)
  obtain ⟨u₃, _, du₃, eq₃, _⟩ := startup_h1_cube M z' c ω (matVecMul (twoLevelSigma M m L c z z' ω) ξ)
  let gb₁ (x : Vec d) := (0 : VectorL2 (cube 0 m)) x + (u₁ x - volumeAverage W u₁.toFun) •
    skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x
  have hgb : gb₁ =ᵐ[volume.restrict W] gb := by
    have hu := ae_restrict_of_ae_restrict_of_subset hWM hu₁
    have hmean : volumeAverage W u₁.toFun = volumeAverage W u := by
      exact congrArg ((volume W).toReal⁻¹ * ·) (integral_congr_ae hu)
    filter_upwards [hu, ae_restrict_of_ae_restrict_of_subset hWM
      (Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) m)))] with x hx hx₀
    change u₁ x = u x at hx
    dsimp only [gb₁, gb]
    rw [hx, hmean, hx₀, Pi.zero_apply, zero_add]
  have hzero (D : Set (Vec d)) : (0 : VectorL2 D) =ᵐ[volume.restrict D]
      (0 : Vec d → Vec d) := Lp.coeFn_zero (Vec d) 2 _
  have eq₁' : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 m) u₁
      (0 : VectorL2 (cube 0 m)) := fun ψ ↦ (eq₁ ψ).trans
    (congrArg Neg.neg (integral_congr_ae ((hzero _).mono fun x hx ↦ by
      change vecDot ((0 : Vec d → Vec d) x) _ = vecDot ((0 : VectorL2 (cube 0 m)) x) _
      rw [hx])))
  obtain ⟨_, hLg, hmiddle⟩ :=
    e_local_tl_equations M γ cstar hM hR 0 z m L hz hML ω u₁ 0 eq₁' u₂ eq₂
  let g₂ : VectorL2 W := hLg.toLp gb₁
  let u₂₁ : H1Function W := u₁.restrict (V := W) (Model.cube_isDomain z L).1 hWM - u₂
  have hu₂₁g (x : Vec d) : u₂₁.grad x = u₁.grad x - u₂.grad x := by
    dsimp only [u₂₁]
    rw [H1Function.sub_grad]
    rfl
  have hu₂₁f (x : Vec d) : u₂₁.toFun x = u₁.toFun x - u₂.toFun x := by
    dsimp only [u₂₁]
    rw [H1Function.sub_toFun]
    rfl
  have eq₂₁ : IsDivFormWeakSolutionOn (coeffField M.nu L ω) W u₂₁ g₂ := by
    intro ψ
    simp_rw [hu₂₁g]
    refine (hmiddle ψ).2.trans (congrArg Neg.neg (integral_congr_ae ?_))
    exact (hLg.coeFn_toLp.symm).mono fun x hx ↦
      congrArg (fun v ↦ vecDot v (ψ.toH1Function.grad x)) hx
  have hgrad₁ := ae_restrict_of_ae_restrict_of_subset (hWV.trans hWM) du₁
  have hgrad₂ := ae_restrict_of_ae_restrict_of_subset hWV du₂
  have hgrad : (fun x ↦ u₂₁.grad x - u₃.grad x) =ᵐ[volume.restrict V]
      threeScaleRemainderGrad M m L c z z' ω ξ := by
    filter_upwards [hgrad₁, hgrad₂, du₃] with x hx hy hz
    rw [hu₂₁g, hx, hy, hz]
    rfl
  have hfun : u₂₁.toFun =ᵐ[volume.restrict V] w := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hWV.trans hWM) hu₁,
      ae_restrict_of_ae_restrict_of_subset hWV hu₂] with x hx hy
    rw [hu₂₁f, hx, hy]
    rfl
  have hmean : volumeAverage V u₂₁.toFun = volumeAverage V w := by
    simp only [volumeAverage, integral_congr_ae hfun]
  have hg₂ : g₂ =ᵐ[volume.restrict W] gb := hLg.coeFn_toLp.trans hgb
  obtain ⟨_, _, hsmall⟩ :=
    e_local_tl_equations M γ cstar hM hR z z' L c hz' hLc ω u₂₁ g₂ eq₂₁ u₃ eq₃
  refine (integral_congr_ae (hgrad.mono fun x hx ↦ ?_)).trans
    ((hsmall φ).2.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · change vecDot (matVecMul (coeffField M.nu c ω x) (threeScaleRemainderGrad M m L c z z' ω ξ x)) _ =
      vecDot (matVecMul (coeffField M.nu c ω x) (u₂₁.grad x - u₃.grad x)) _
    change u₂₁.grad x - u₃.grad x = _ at hx
    rw [hx]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hWV hg₂, hfun] with x hx hy
    change vecDot (g₂ x + (u₂₁ x - volumeAverage V u₂₁.toFun) • _) _ = vecDot (g' x) _
    change u₂₁ x = w x at hy
    rw [hx, hy, hmean]

end AZCondensed.TwoLevel
