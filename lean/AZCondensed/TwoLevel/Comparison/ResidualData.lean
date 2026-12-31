module

public import AZCondensed.Frozen.Defs.twoLevelDifference
public import AZCondensed.Frozen.Defs.twoLevelFreshDifference
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import Homogenization.Sobolev.L2Ambient
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.DirichletMap.Boundary
public import Algsuperdiff.Section5.Support.CubeCarrier

/-! # Sobolev realizations of the local fresh comparisons -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open scoped ENNReal

namespace AZCondensed.TwoLevel

variable {d : ℕ}

/-- A smaller cube with centre in the middle ninth of the larger one is contained in it. -/
theorem twoLevel_inner_cube_subset {x z : Vec d} {m i : ℤ}
    (hx : x ∈ cube z (m - 2)) (hi : i < m) : cube x i ⊆ cube z m := by
  refine (Prelim.cube_subset_cube_iff hi.le x z).2 ?_
  have hnorm : ‖x - z‖ ≤ (1 / 2) * (3 : ℝ) ^ (m - 2) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (Prelim.mem_cube_iff_coord.1 hx j).le
  have hpow : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ (m - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hnorm hpow
  norm_num at hnorm hpow
  linarith only [hnorm, hpow, show 0 < (3 : ℝ) ^ m by positivity]

/-- The value and gradient representatives of a zero-trace Sobolev element. -/
@[expose] noncomputable def comparisonZeroTraceH1 [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (w : ZeroTraceSobolev U) : H1Function U where
  toFun := w.toL2
  grad := hilbertVectorL2ToVectorL2 w.gradient
  memL2 := Lp.memLp _
  gradMemL2 := (memLp_pi_iff.1 (Lp.memLp _))
  hasWeakGradient := by
    let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
    obtain ⟨v, h₁, h₂⟩ := ZeroTraceSobolev.exists_h10Function hU w
    have hf : v.toH1Function.toFun =ᵐ[volume.restrict U] w.toL2 := by
      rw [← h₁]
      exact v.toH1Function.coeFn_toScalarL2.symm
    have hg : v.toH1Function.grad =ᵐ[volume.restrict U] hilbertVectorL2ToVectorL2 w.gradient := by
      rw [← h₂]
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
        v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
      rw [hx, hx']
      rfl
    intro i φ hφ hφc hφU
    refine (integral_congr_ae (hf.symm.mono fun _ hx ↦ congrArg (· * _) hx)).trans ?_
    rw [v.toH1Function.hasWeakGradient i φ hφ hφc hφU]
    exact congrArg Neg.neg (integral_congr_ae (hg.mono fun x hx ↦ congrArg (fun G ↦ G i * φ x) hx))

/-- The paper's comparison (U-v_{Q,m-L,ξ}-ℓ_{η-ξ}), realized in (H^1(Q)). -/
@[expose] noncomputable def freshComparisonH1 (M : ABKModel d) (z : Vec d) (m L : ℤ)
    (ω : ℤ → ShellField d) (η ξ : Vec d) : H1Function (cube z m) :=
  haveI := neZero_of_model M
  let hU : IsOpenBoundedConvexDomain (cube z m) := isOpenBoundedConvexDomain_cubeSetAt z m
  let hD : IsOpen (cube z m) ∧ Bornology.IsBounded (cube z m) :=
    ⟨hU.isOpen, hU.isBoundedDomain.isBounded⟩
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hD.2
  comparisonZeroTraceH1 hU (solutionZeroTrace (cube z m) hD a ha η 0) -
    comparisonZeroTraceH1 hU (freshSolutionZeroTrace M z m (m - L).toNat ω ξ)

theorem freshComparisonH1_toFun (M : ABKModel d) (z : Vec d) (m L : ℤ)
    (ω : ℤ → ShellField d) (η ξ : Vec d) :
    (freshComparisonH1 M z m L ω η ξ).toFun = fun x ↦
      harmonicCubeFun M z m ω η x - freshSolutionFun M z m (m - L).toNat ω ξ x - vecDot (η - ξ) x := by
  have := neZero_of_model M
  funext x
  have he : vecDot (η - ξ) x = vecDot η x - vecDot ξ x := by
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [freshComparisonH1, H1Function.sub_toFun, comparisonZeroTraceH1, harmonicCubeFun,
    solutionFun, freshSolutionFun, he]
  ring

/-- The Sobolev residual on the common cube, equal to (w_{\rm pc}-\Xi). -/
@[expose] noncomputable def twoLevelResidualH1 (M : ABKModel d) (m L c : ℤ) (z : Vec d)
    (hS : cube z L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    H1Function (cube z L) :=
  let hQ : IsOpen (cube z L) := (Model.cube_isDomain z L).1
  (freshComparisonH1 M 0 m c ω ξ ξ).restrict hQ hS -
    freshComparisonH1 M z L c ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ) ξ

theorem twoLevelResidualH1_toFun (M : ABKModel d) (m L c : ℤ) (z : Vec d)
    (hS : cube z L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    (twoLevelResidualH1 M m L c z hS ω ξ).toFun =
      twoLevelDifference M m L z ω ξ - twoLevelFreshDifference M m L c z ω ξ := by
  funext x
  rw [twoLevelResidualH1, H1Function.sub_toFun]
  change (freshComparisonH1 M 0 m c ω ξ ξ).toFun x -
    (freshComparisonH1 M z L c ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ) ξ).toFun x = _
  rw [freshComparisonH1_toFun, freshComparisonH1_toFun]
  simp only [twoLevelDifference, twoLevelFreshDifference, Pi.sub_apply, sub_self, vecDot_zero_left, sub_zero]
  ring

end AZCondensed.TwoLevel
