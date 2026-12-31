module

public import AZCondensed.Defs.Interface.RestrictionForcing
public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Frozen.coeffField_isUniformlyElliptic
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.DirichletMap.Boundary
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Provider.DivergenceContraction
import Algsuperdiff.Section5.Support.SkewTransfer
import Homogenization.Sobolev.H1.Algebra.H1Function
import Homogenization.Sobolev.Foundations.MeanZero

/-! # The restriction equation tested against zero-trace functions -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Provider
open Algsuperdiff.Section5.Support DivergenceFormProcess.Decay
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem child_subset_parent_for_restriction {y z : Vec d} {i j : ℤ}
    (hi : i < j) (hz : z ∈ cube y (j - 2)) : cube z i ⊆ cube y j := by
  intro x hx
  rw [Prelim.mem_cube_iff_coord] at hx hz ⊢
  have hscale : (3 : ℝ) ^ i ≤ 3 ^ (j - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at hscale
  have hscale' : (3 : ℝ) ^ (j - 2) = 3 ^ j / 9 := by
    rw [zpow_sub₀ (by norm_num)]
    norm_num
  intro l
  have h := hz l
  rw [hscale'] at h
  rw [show x l - y l = (x l - z l) + (z l - y l) by ring]
  exact (abs_add_le _ _).trans_lt (by
    linarith only [hx l, h, hscale, zpow_pos (by norm_num : (0 : ℝ) < 3) j])

private theorem restriction_increment_regular (M : ABKModel d) (ω : ℤ → ShellField d)
    {i j : ℤ} (hij : i ≤ j) :
    let K := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
    (∀ x, matTranspose (K x) = -K x) ∧
      ∀ a b : Fin d, ContDiff ℝ 1 (fun x ↦ K x a b) := by
  classical
  intro K
  by_cases h : Cutoff.LowerTailGood ω
  · have hk (x : Vec d) : K x = Cutoff.finiteShellIncrement ω i j x := by
      dsimp only [K]
      rw [coeffField, dite_eq_left h, coeffField, dite_eq_left h,
        Cutoff.coefficientCutoff_apply, Cutoff.coefficientCutoff_apply, add_sub_add_left_eq_sub]
      exact Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, h⟩ hij x
    refine ⟨fun x ↦ hk x ▸ ?_, fun a b ↦ ?_⟩
    · exact Cutoff.finiteShellIncrement_skew ω i j x
    · simpa only [K, coeffField, dite_eq_left h, Cutoff.coefficientCutoff_apply,
        add_sub_add_left_eq_sub] using contDiff_one_cutoff_sub_entry ⟨ω, h⟩ hij a b
  · have hk (x : Vec d) : K x = 0 := by
      dsimp only [K]
      rw [coeffField, dite_eq_right h, coeffField, dite_eq_right h, sub_self]
    simp_rw [hk]
    constructor
    · intro x
      simp [matTranspose]
    · intro a b
      exact contDiff_const

/-- The two equivalent child forcings are in L² and give the same weak equation
against every zero-trace H¹ test. -/
theorem restricted_difference_h10_equations (M : ABKModel d) (y z : Vec d) (j i : ℤ)
    (hz : z ∈ cube y (j - 2)) (hij : i < j) (ω : ℤ → ShellField d)
    (u : H1Function (cube y j)) (g : VectorL2 (cube y j))
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu j ω) (cube y j) u g)
    (v : H1Function (cube z i))
    (hv : IsDivFormWeakSolutionOn (coeffField M.nu i ω) (cube z i) v 0) :
    let V := cube z i
    let K := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
    MemVectorL2 V (fun x ↦ g x + matVecMul (K x) (u.grad x)) ∧
    MemVectorL2 V (restrictionForcing M i j V ω u.toFun g) ∧
    ∀ φ : H10Function V,
      let L := ∫ x in V, vecDot (matVecMul (coeffField M.nu i ω x)
        (u.grad x - v.grad x)) (φ.toH1Function.grad x)
      L = -(∫ x in V, vecDot (g x + matVecMul (K x) (u.grad x))
          (φ.toH1Function.grad x)) ∧
      L = -(∫ x in V, vecDot (restrictionForcing M i j V ω u.toFun g x)
          (φ.toH1Function.grad x)) := by
  intro V K
  have hV : IsOpenBoundedConvexDomain V := by
    rw [show V = cube z i from rfl, Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn V) := hV.isFiniteMeasure_restrict_volume
  have hsub := child_subset_parent_for_restriction hij hz
  let U := u.restrict hV.isOpen hsub
  let a := coeffField M.nu i ω
  let b := coeffField M.nu j ω
  let c := volumeAverage V u.toFun
  let w := U - H1Function.const c
  obtain ⟨hsk, hK⟩ := restriction_increment_regular M ω hij.le
  let H := fun x ↦ (u x - c) • skewFieldDiv K x
  let J := fun x ↦ matVecMul (K x) (u.grad x)
  have he (m : ℤ) := coeffField_isUniformlyElliptic M.nu_pos m ω hV.isBoundedDomain.isBounded
  have hg : MemVectorL2 V g := (Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmul {f : Vec d → Vec d} (hf : MemVectorL2 V f) (m : ℤ) :
      MemVectorL2 V (fun x ↦ matVecMul (coeffField M.nu m ω x) (f x)) :=
    DirichletMap.memVectorL2_coeff_mul (he m) hf
  have hJ : MemVectorL2 V J := by
    convert (hmul U.grad_memVectorL2 j).sub (hmul U.grad_memVectorL2 i) using 1
    ext x l
    exact congrFun (Matrix.sub_mulVec _ _ _) l
  have hwf (x : Vec d) : w.toFun x = u x - c := by
    rw [H1Function.sub_toFun]
    change u x - (H1Function.const (U := V) c).toFun x = u x - c
    rw [H1Function.const_apply]
  have hH : MemVectorL2 V H := by
    apply (memLp_pi_iff).2
    intro l
    have hc := continuous_skewFieldDiv_apply hK l
    obtain ⟨C, hC⟩ := hV.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hc.continuousOn
    have hm : MemLp (fun x ↦ skewFieldDiv K x l) ⊤ (volume.restrict V) :=
      memLp_top_of_bound hc.aestronglyMeasurable C
        ((ae_restrict_mem hV.isOpen.measurableSet).mono fun x hx ↦ hC x (subset_closure hx))
    have hp := hm.fun_mul (r := 2) w.memL2
    simpa only [H, Pi.smul_apply, smul_eq_mul, ← hwf, mul_comm] using hp
  have hw (x : Vec d) : w.grad x = u.grad x := by
    rw [H1Function.sub_grad]
    change U.grad x - (H1Function.const (U := V) c).grad x = u.grad x
    rw [H1Function.grad_const, sub_zero]
    rfl
  refine ⟨hg.add hJ, hg.add hH, fun φ ↦ ?_⟩
  let F (f : Vec d → Vec d) := ∫ x in V, vecDot (f x) (φ.toH1Function.grad x)
  have hadd {f g : Vec d → Vec d} (hf : MemVectorL2 V f) (hg : MemVectorL2 V g) :
      F (f + g) = F f + F g := by
    simpa only [F, Pi.add_apply, vecDot_add_left] using
      integral_add (integrableOn_vecDot_of_memVectorL2 hf φ.toH1Function.grad_memVectorL2)
        (integrableOn_vecDot_of_memVectorL2 hg φ.toH1Function.grad_memVectorL2)
  have hab : F (fun x ↦ matVecMul (a x) (u.grad x - v.grad x)) +
      F ((fun x ↦ matVecMul (a x) (v.grad x)) + J) =
        F (fun x ↦ matVecMul (b x) (u.grad x)) := by
    have hm : MemVectorL2 V (fun x ↦ matVecMul (a x) (u.grad x - v.grad x)) := by
      simpa only [H1Function.sub_grad, show U.grad = u.grad from rfl] using
        hmul (U - v).grad_memVectorL2 i
    rw [← hadd hm ((hmul v.grad_memVectorL2 i).add hJ)]
    congr 1
    funext x
    change (a x).mulVec (u.grad x - v.grad x) +
      ((a x).mulVec (v.grad x) + (b x - a x).mulVec (u.grad x)) = (b x).mulVec (u.grad x)
    rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
    abel
  have hu' : F (fun x ↦ matVecMul (b x) (u.grad x)) = -F g :=
    isDivFormWeakSolutionOn_restrict hV.isOpen hsub hu φ
  have hv' : F (fun x ↦ matVecMul (a x) (v.grad x)) = 0 := by
    simpa only [F, Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hv φ
  have hHJ : F H = F J := by
    simp only [F, H, J, ← hwf]
    change (∫ x in V, vecDot (w x • matFieldDiv K x) (φ.toH1Function.grad x)) = _
    rw [integral_vecDot_smul_matFieldDiv_eq_integral_vecDot_matVecMul hV hK hsk w φ]
    simp only [hw, K]
  rw [hadd (hmul v.grad_memVectorL2 i) hJ, hv', zero_add, hu'] at hab
  change F (fun x ↦ matVecMul (a x) (u.grad x - v.grad x)) = -F (g + J) ∧
    F (fun x ↦ matVecMul (a x) (u.grad x - v.grad x)) = -F (g + H)
  rw [hadd hg hJ, hadd hg hH, hHJ]
  exact ⟨by linarith only [hab], by linarith only [hab]⟩

open Homogenization.Book.Ch02 in
/-- The center separation gives the shell range separation for all points of two children. -/
theorem child_cube_range_separation (i : ℤ) {z z' : Vec d}
    (hsep : (1 + Real.sqrt d) * (3 : ℝ) ^ i ≤ ‖z - z'‖) :
    ∀ x ∈ cube z i, ∀ x' ∈ cube z' i, Real.sqrt d * (3 : ℝ) ^ i ≤ vecNorm (x - x') := by
  intro x hx x' hx'
  have hc : ∀ {w v : Vec d}, w ∈ cube v i → dist w v < (3 : ℝ) ^ i / 2 := by
    intro w v hw
    rw [dist_eq_norm, pi_norm_lt_iff (by positivity)]
    intro l
    simpa only [Pi.sub_apply, Real.norm_eq_abs, one_div_mul_eq_div] using
      Prelim.mem_cube_iff_coord.1 hw l
  have ht := dist_triangle4_left x x' z z'
  rw [dist_eq_norm x x', dist_eq_norm z z'] at ht
  have hs : Real.sqrt d * (3 : ℝ) ^ i ≤ ‖x - x'‖ := by
    linarith only [hsep, ht, hc hx, hc hx']
  refine hs.trans ((pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).2 fun l ↦ ?_)
  exact PiLp.norm_apply_le (WithLp.toLp 2 (x - x')) l

end AZCondensed.Maximal
