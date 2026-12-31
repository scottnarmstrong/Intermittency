module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Model.Series.Realization
import AZCondensed.Prelim.Cubes.Geometry

/-! The restriction equation used to estimate fluctuations of the cell matrix. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped ENNReal

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem harmonicCube_realization (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (cube z m),
      u.toFun =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω ξ ∧
      u.grad =ᵐ[volume.restrict (cube z m)] harmonicCubeGrad M z m ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 := by
  have := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let a := coeffField M.nu m ω
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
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
  · filter_upwards [htest, Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x ht hz
    rw [ht, hz]

/-- Proposition 8.4 (cell difference equation). On the comparison cell, the difference of the upper
and lower Dirichlet solutions satisfies the weak equation with localized skew-divergence forcing.
The as-yet unlanded restrictionForcing definition from IF3 is unfolded in
the restriction-equation premise. -/
theorem cell_difference_weak_equation_of_inputs
    (restriction_weak_equations :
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
        let g' := fun x ↦ g x + (u.toFun x - volumeAverage V u.toFun) • skewFieldDiv a x
        MemVectorL2 V (fun x ↦ g x + matVecMul (a x) (u.grad x)) ∧
        MemVectorL2 V g' ∧
        ∀ φ : H10Function V,
          let L := ∫ x in V, vecDot (matVecMul (coeffField M.nu i ω x)
            (u.grad x - v.grad x)) (φ.toH1Function.grad x)
          L = -(∫ x in V, vecDot (g x + matVecMul (a x) (u.grad x))
              (φ.toH1Function.grad x)) ∧
          L = -(∫ x in V, vecDot (g' x) (φ.toH1Function.grad x)))
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (c j : ℤ) (hgap : blockLength γ ≤ c - j)
    (z : Vec d) (hz : z ∈ cube 0 (c - 2))
    (_hgrid : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (j - 2) • fun i ↦ (k i : ℝ))
    (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    let V := cube z j
    let u := harmonicCubeFun M 0 c ω ξ
    let g' := fun x ↦ (u x - volumeAverage V u) •
      skewFieldDiv (fun x ↦ coeffField M.nu c ω x - coeffField M.nu j ω x) x
    MemVectorL2 V g' ∧
    ∀ φ : H10Function V,
      (∫ x in V, vecDot (matVecMul (coeffField M.nu j ω x)
        (harmonicCubeGrad M 0 c ω ξ x - harmonicCubeGrad M z j ω ξ x))
        (φ.toH1Function.grad x)) = -(∫ x in V, vecDot (g' x) (φ.toH1Function.grad x)) := by
  let V := cube z j
  let W := cube (0 : Vec d) c
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ₁ : γ < 1 := by rw [← hM.1]; linarith [M.shellPrefix.gamma_le_quarter]
  have hh : 0 < blockLength γ :=
    Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
  have hsub : V ⊆ W := by
    have hj : j ≤ c - 1 := by omega
    intro x hx
    rw [Prelim.mem_cube_iff_coord] at hz hx ⊢
    intro i
    have hp : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ (c - 1) :=
      zpow_le_zpow_right₀ (by norm_num) hj
    have hpow : (3 : ℝ) ^ (c - 1) = 3 * (3 : ℝ) ^ (c - 2) := by
      rw [show c - 1 = c - 2 + 1 by omega, zpow_add_one₀ (by norm_num), mul_comm]
    have hpow' : (3 : ℝ) ^ c = 9 * (3 : ℝ) ^ (c - 2) := by
      rw [show c = c - 2 + 2 by omega, zpow_add₀ (by norm_num), mul_comm]
      norm_num
    calc
      |x i - (0 : Vec d) i| = |(x i - z i) + (z i - (0 : Vec d) i)| := by congr 1; ring
      _ ≤ |x i - z i| + |z i - (0 : Vec d) i| := abs_add_le _ _
      _ < _ := by linarith only [hx i, hz i, hp, hpow, hpow', zpow_pos (by norm_num : (0 : ℝ) < 3) (c - 2)]
  obtain ⟨u, huf, hug, hu⟩ := harmonicCube_realization M 0 c ω ξ
  obtain ⟨v, _, hvg, hv⟩ := harmonicCube_realization M z j ω ξ
  have hu' : IsDivFormWeakSolutionOn (coeffField M.nu c ω) W u (0 : VectorL2 W) := by
    intro φ
    refine (hu φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict W)] with x hx
    rw [hx]
  have h := restriction_weak_equations M γ cstar hM hR 0 z c j hz hgap ω u 0 hu' v hv
  dsimp only at h ⊢
  let a := fun x ↦ coeffField M.nu c ω x - coeffField M.nu j ω x
  let f := fun x ↦ (harmonicCubeFun M 0 c ω ξ x -
    volumeAverage V (harmonicCubeFun M 0 c ω ξ)) • skewFieldDiv a x
  have hf : (fun x ↦ (0 : VectorL2 W) x +
      (u.toFun x - volumeAverage V u.toFun) • skewFieldDiv a x) =ᵐ[volume.restrict V] f := by
    have huf' := ae_restrict_of_ae_restrict_of_subset hsub huf
    have hav : volumeAverage V u.toFun = volumeAverage V (harmonicCubeFun M 0 c ω ξ) := by
      unfold volumeAverage
      rw [integral_congr_ae huf']
    filter_upwards [huf', ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_zero (Vec d) 2 (volume.restrict W))] with x hx hzero
    change (0 : VectorL2 W) x = (0 : Vec d) at hzero
    simp only [f, hx, hav, hzero, zero_add]
  refine ⟨h.2.1.ae_eq hf, fun φ ↦ ?_⟩
  have hleft := (h.2.2 φ).2
  refine (integral_congr_ae ?_).trans (hleft.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hug, hvg] with x hx hy
    rw [hx, hy]
  · filter_upwards [hf] with x hx
    rw [hx]

end
end AZCondensed.Slopes
