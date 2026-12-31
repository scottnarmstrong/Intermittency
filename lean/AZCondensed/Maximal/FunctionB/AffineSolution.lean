module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Sobolev.Foundations.CoerciveH1
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # The Sobolev realization of the affine Dirichlet map. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem affine_cube_realization (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ (u : H1Function (cube z m)),
      u.toFun =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω ξ ∧
        u.grad =ᵐ[volume.restrict (cube z m)] harmonicCubeGrad M z m ω ξ := by
  let : NeZero d := neZero_of_model M
  let Q := cube z m
  have hQ : IsOpenBoundedConvexDomain Q := by
    refine ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1.isBoundedDomain, ?_⟩
    change Convex ℝ (cube z m)
    rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hQ.isBoundedDomain.isBounded
  let w := solutionZeroTrace Q ⟨hQ.1, hQ.isBoundedDomain.isBounded⟩ a ha ξ 0
  obtain ⟨v, hv, hvg⟩ := ZeroTraceSobolev.exists_h10Function hQ w
  let u := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain ξ + v.toH1Function
  have hV : v.toH1Function.grad =ᵐ[volume.restrict Q]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) := by
    rw [← hvg]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
      v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
    rw [hx, hx']
    rfl
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [v.toH1Function.coeFn_toScalarL2] with x hx
    rw [harmonicCubeFun, solutionFun, ← hv, hx]
    change (H1Function.affineOnIsSobolevRegularDomain _ ξ + v.toH1Function).toFun x = _
    simp only [H1Function.add_toFun, H1Function.affineOnIsSobolevRegularDomain_apply]
    rfl
  · filter_upwards [hV] with x hx
    rw [harmonicCubeGrad, solutionGrad, ← hx]
    change (H1Function.affineOnIsSobolevRegularDomain _ ξ + v.toH1Function).grad x = _
    simp only [H1Function.add_grad, H1Function.affineOnIsSobolevRegularDomain_grad]

/-- The solution and gradient packaged as a Sobolev function on their cube. -/
@[expose] noncomputable def harmonicCubeSobolev (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) : H1Function (cube z m) where
  toFun := harmonicCubeFun M z m ω ξ
  grad := harmonicCubeGrad M z m ω ξ
  memL2 := by
    obtain ⟨u, hu, _⟩ := affine_cube_realization M z m ω ξ
    exact u.memL2.ae_eq hu
  gradMemL2 i := by
    obtain ⟨u, _, hu⟩ := affine_cube_realization M z m ω ξ
    exact (u.gradMemL2 i).ae_eq (hu.mono fun _ eq ↦ congrFun eq i)
  hasWeakGradient := by
    obtain ⟨u, hu, hg⟩ := affine_cube_realization M z m ω ξ
    intro i φ hφ hφc hφQ
    have H := u.hasWeakGradient i φ hφ hφc hφQ
    have hv : (∫ x in cube z m, harmonicCubeFun M z m ω ξ x *
        (fderiv ℝ φ x) (basisVec i)) =
        ∫ x in cube z m, u.toFun x * (fderiv ℝ φ x) (basisVec i) :=
      integral_congr_ae (hu.mono fun _ eq ↦ by dsimp only; rw [eq])
    have hd : (∫ x in cube z m, harmonicCubeGrad M z m ω ξ x i * φ x) =
        ∫ x in cube z m, u.grad x i * φ x :=
      integral_congr_ae (hg.mono fun _ eq ↦ by dsimp only; rw [eq])
    rwa [hv, hd]

/-- The Sobolev realization satisfies the zero-forcing weak equation. -/
theorem harmonicCubeSobolev_isDivFormWeakSolutionOn (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) (harmonicCubeSobolev M z m ω ξ) 0 := by
  let : NeZero d := neZero_of_model M
  let Q := cube z m
  have hQ : IsOpen Q ∧ Bornology.IsBounded Q :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hQ.2
  let w := solutionZeroTrace Q hQ a ha ξ 0
  intro φ
  have hp : φ.toH1Function.grad =ᵐ[volume.restrict Q]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ)) := by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
      φ.toH1Function.coeFn_gradToHilbertVectorL2] with y hy hy'
    rw [hy, hy']
    rfl
  have H := (eq_solution_iff Q hQ a ha ξ 0 w).1 rfl (ZeroTraceSobolev.ofH10Function φ)
  have he : (∫ x in Q, vecDot (matVecMul (a x) (harmonicCubeGrad M z m ω ξ x))
      (φ.toH1Function.grad x)) =
      ∫ x in Q, vecDot (matVecMul (a x) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ)) x) :=
    integral_congr_ae (hp.mono fun _ eq ↦ by dsimp only; rw [eq]; rfl)
  change (∫ x in Q, vecDot (matVecMul (a x) (harmonicCubeGrad M z m ω ξ x))
    (φ.toH1Function.grad x)) = -∫ x in Q, vecDot ((0 : Vec d → Vec d) x) (φ.toH1Function.grad x)
  rw [he, H]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict Q)] with y hy
  rw [hy, Pi.zero_apply, vecDot_zero_left, vecDot_zero_left]

/-- Interior cubes and the parent cube in the local comparison are contained in the parent. -/
theorem local_cube_subset_of_centre {z₀ x : Vec d} {m₀ j : ℤ}
    (hx : x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) :
    cube x j ⊆ cube z₀ m₀ := by
  rcases hx with ⟨hx, hxj⟩ | ⟨rfl, rfl⟩
  · have hcont : x - z₀ ∈ openCubeSet (originCube d (m₀ - 1)) := by
      have hx' : x - z₀ ∈ openCubeSet (originCube d (m₀ - 2)) := by
        simpa only [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
          using hx
      rw [mem_openCubeSet_originCube_iff] at hx' ⊢
      have hle : (3 : ℝ) ^ (m₀ - 2) ≤ 3 ^ (m₀ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      intro i
      exact ⟨by linarith only [hle, (hx' i).1], by linarith only [hle, (hx' i).2]⟩
    -- Both coordinates of the point displacement fit inside the parent radius.
    apply (Prelim.cube_subset_cube_iff (by omega) x z₀).2
    have hn : ‖x - z₀‖ ≤ (1 / 2 : ℝ) * 3 ^ (m₀ - 1) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      have H := (mem_openCubeSet_originCube_iff.mp hcont i)
      exact ⟨by linarith only [H.1], H.2.le⟩
    have hj' : (3 : ℝ) ^ j ≤ 3 ^ (m₀ - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have he : (3 : ℝ) ^ (m₀ - 1) * 3 = 3 ^ m₀ := by
      rw [← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
    linarith only [hn, hj', he, zpow_pos (by norm_num : (0 : ℝ) < 3) (m₀ - 1)]
  · exact Set.Subset.rfl

end AZCondensed.Maximal
