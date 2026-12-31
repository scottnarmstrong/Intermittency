module

public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import AZCondensed.Maximal.FunctionB.AffineSolution
public import AZCondensed.Frozen.Defs.solutionFun
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Solution.Poincare
import AZCondensed.Prelim.DirichletMap.Linearity
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Ambient.CoefficientFieldHilbert
import Algsuperdiff.Section5.Support.ConstantInvariance

/-! # The constant-coefficient zero-trace correction and its affine boundary case. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open scoped RealInnerProductSpace

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem harmonicPairing_eq_inner {Q : Set (Vec d)} (f g : HilbertVectorL2 Q) :
    (∫ x in Q, vecDot (hilbertVectorL2ToVectorL2 f x) (hilbertVectorL2ToVectorL2 g x)) =
      inner ℝ f g := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 f, coeFn_hilbertVectorL2ToVectorL2 g] with x hf hg
  rw [hf, hg]
  simp only [HilbertVec.inner_def, vecDot]

/-- The value of the zero-trace correction with unit coefficient, acting
on a Hilbert-vector forcing. -/
noncomputable def harmonicCorrectionL2 [NeZero d] (x : Vec d) (i : ℤ) :
    HilbertVectorL2 (cube x i) →L[ℝ] ScalarL2 (cube x i) := by
  let Q := cube x i
  have hQ : IsOpen Q ∧ Bornology.IsBounded Q :=
    ⟨(Model.cube_isDomain x i).1, (Model.cube_isDomain x i).2.1⟩
  let a : CoeffField d := fun _ ↦ 1
  let ha := cube_isUniformlyElliptic_identity x i
  let z (g : HilbertVectorL2 Q) :=
    solutionZeroTrace Q hQ a ha 0 (hilbertVectorL2ToVectorL2 g)
  have hz0 : z 0 = 0 := by
    symm
    apply (eq_solution_iff Q hQ a ha 0 _ 0).2
    intro w
    have hzero := Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict Q)
    calc
      _ = (0 : ℝ) := by
        apply integral_eq_zero_of_ae
        filter_upwards [hzero] with y hy
        rw [map_zero, map_zero, hy, Pi.zero_apply, zero_add]
        change vecDot ((1 : Mat d).mulVec 0) _ = _
        rw [Matrix.one_mulVec, vecDot_zero_left]
        rfl
      _ = _ := by
        symm
        rw [map_zero, neg_eq_zero]
        apply integral_eq_zero_of_ae
        filter_upwards [hzero] with y hy
        rw [hy, Pi.zero_apply, vecDot_zero_left]
        rfl
  let L : HilbertVectorL2 Q →ₗ[ℝ] ScalarL2 Q :=
    { toFun := fun g ↦ ZeroTraceSobolev.toL2 (z g)
      map_add' := by
        intro f g
        simp only [z, map_add]
        have h := (DirichletMap.solution_smul_add hQ ha 1 0 0
          (hilbertVectorL2ToVectorL2 f) (hilbertVectorL2ToVectorL2 g)).1
        simp only [one_smul, zero_add] at h
        rw [h, map_add]
      map_smul' := by
        intro c f
        have h := (DirichletMap.solution_smul_add hQ ha c 0 0
          (hilbertVectorL2ToVectorL2 f) 0).1
        simp only [smul_zero, add_zero] at h
        have h' : z (c • f) = c • z f + z 0 := by
          simpa only [z, map_smul, map_zero] using h
        change ZeroTraceSobolev.toL2 (z (c • f)) = c • ZeroTraceSobolev.toL2 (z f)
        rw [h', hz0, add_zero, map_smul] }
  refine ⟨L, ?_⟩
  obtain ⟨K, hK, HP⟩ := Model.exists_poincare_zeroTraceSobolev hQ.1 hQ.2
  suffices H : ∀ g, ‖L g‖ ≤ K * ‖g‖ from (L.mkContinuous K H).continuous
  intro g
  have hgrad : ‖ZeroTraceSobolev.gradient (z g)‖ ≤ ‖g‖ := by
    let V := ZeroTraceSobolev.gradient (z g)
    have H := (eq_solution_iff Q hQ a ha 0 _ (z g)).1 rfl (z g)
    change (∫ y in Q, vecDot (matVecMul (1 : Mat d) (0 + hilbertVectorL2ToVectorL2 V y))
      (hilbertVectorL2ToVectorL2 V y)) =
      -∫ y in Q, vecDot (hilbertVectorL2ToVectorL2 g y) (hilbertVectorL2ToVectorL2 V y) at H
    simp only [zero_add, show ∀ y : Vec d, matVecMul (1 : Mat d) y = y from Matrix.one_mulVec] at H
    rw [harmonicPairing_eq_inner, harmonicPairing_eq_inner, real_inner_self_eq_norm_sq] at H
    rcases (norm_nonneg V).eq_or_lt with h | h
    · rw [← h]
      exact norm_nonneg _
    · apply (mul_le_mul_iff_left₀ h).mp
      calc
        ‖V‖ * ‖V‖ = -inner ℝ g V := by rwa [← sq]
        _ ≤ |inner ℝ g V| := neg_le_abs _
        _ ≤ ‖g‖ * ‖V‖ := abs_real_inner_le_norm _ _
  exact (HP (z g)).trans (mul_le_mul_of_nonneg_left hgrad hK)

private theorem local_harmonic_force_eq [NeZero d] (x : Vec d) (i : ℤ) (u : H1Function (cube x i)) :
    let a : CoeffField d := fun _ ↦ 1
    let ha := cube_isUniformlyElliptic_identity x i
    let grad := u.gradToHilbertVectorL2
    (DirichletMap.memVectorL2_coeff_mul ha u.grad_memVectorL2).toLp
      (fun y ↦ matVecMul (a y) (u.grad y)) = hilbertVectorL2ToVectorL2 grad := by
  intro a ha grad
  apply Lp.ext
  filter_upwards [(DirichletMap.memVectorL2_coeff_mul ha u.grad_memVectorL2).coeFn_toLp,
    coeFn_hilbertVectorL2ToVectorL2 grad, u.coeFn_gradToHilbertVectorL2] with y h1 h2 h3
  rw [h1, h2, h3]
  exact Matrix.one_mulVec _

/-- The harmonic residual is the normalized norm of the zero-trace correction. -/
theorem localHarmonicResidual_eq_norm_correction [NeZero d] (x : Vec d) (i : ℤ)
    (u : H1Function (cube x i)) :
    localHarmonicResidual x i u =
      (3 : ℝ) ^ (-i) * ‖harmonicCorrectionL2 x i u.gradToHilbertVectorL2‖ /
        Real.sqrt (volume (cube x i)).toReal := by
  let Q := cube x i
  let hQ := Model.cube_isDomain x i
  let w := solutionZeroTrace Q ⟨hQ.1, hQ.2.1⟩ (fun _ ↦ (1 : Mat d))
    (cube_isUniformlyElliptic_identity x i) 0 (hilbertVectorL2ToVectorL2 u.gradToHilbertVectorL2)
  have hEq : (fun y ↦ u y - localHarmonicReplacement x i u y) =
      fun y ↦ -ZeroTraceSobolev.toL2 w y := by
    funext y
    rw [localHarmonicReplacement, local_harmonic_force_eq x i u]
    change u y - (u y + (vecDot 0 y + ZeroTraceSobolev.toL2 w y)) = _
    rw [vecDot_zero_left, zero_add]
    ring
  rw [localHarmonicResidual, hEq, normalizedL2On_neg, normalizedL2On_eq_toReal_eLpNorm_div (Lp.memLp _)]
  rw [← Lp.norm_def, ← mul_div_assoc]
  rfl

/-- The harmonic replacement on the full affine Dirichlet cube is the
affine boundary datum. -/
theorem localHarmonicReplacement_affine_cube [NeZero d] (M : ABKModel d) (x : Vec d) (i : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    localHarmonicReplacement x i (harmonicCubeSobolev M x i ω ξ) =ᵐ[volume.restrict (cube x i)]
      fun y ↦ vecDot ξ y := by
  let Q := cube x i
  have hQ : IsOpenBoundedConvexDomain Q := by
    refine ⟨(Model.cube_isDomain x i).1, (Model.cube_isDomain x i).2.1.isBoundedDomain, ?_⟩
    change Convex ℝ (cube x i)
    rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  let a := coeffField M.nu i ω
  let hD : IsOpen Q ∧ Bornology.IsBounded Q := ⟨hQ.1, hQ.isBoundedDomain.isBounded⟩
  let w := solutionZeroTrace Q hD a (coeffField_isUniformlyElliptic M.nu_pos i ω hD.2) ξ 0
  let v := harmonicCubeSobolev M x i ω ξ
  let ha := cube_isUniformlyElliptic_identity x i
  let G := hilbertVectorL2ToVectorL2 v.gradToHilbertVectorL2
  have hG : G =ᵐ[volume.restrict Q] fun y ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) y := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.gradToHilbertVectorL2,
      v.coeFn_gradToHilbertVectorL2] with y hy hy'
    rw [hy, hy']
    rfl
  have hw : (-w) = solutionZeroTrace Q hD (fun _ ↦ (1 : Mat d)) ha 0 G := by
    apply (eq_solution_iff Q hD _ ha 0 G (-w)).2
    intro φ
    let Φ := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
    let W := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)
    have hconst : (∫ y in Q, vecDot ξ (Φ y)) = 0 := by
      obtain ⟨t, _, ht⟩ := ZeroTraceSobolev.exists_h10Function hQ φ
      have ht' : Φ =ᵐ[volume.restrict Q] t.toH1Function.grad := by
        unfold Φ
        rw [← ht]
        filter_upwards [coeFn_hilbertVectorL2ToVectorL2 t.toH1Function.gradToHilbertVectorL2,
          t.toH1Function.coeFn_gradToHilbertVectorL2] with y hy hy'
        rw [hy, hy']
        rfl
      have h := integral_congr_ae (ht'.fun_comp (vecDot ξ))
      exact h.trans (setIntegral_vecDot_const_H10_eq_zero hQ.isBoundedDomain.volume_lt_top.ne t ξ)
    have hleft : (∫ y in Q, vecDot (matVecMul (1 : Mat d)
        (0 + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (-w)) y)) (Φ y)) =
        -(∫ y in Q, vecDot (W y) (Φ y)) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg W] with y hy
      simp only [zero_add, show ∀ y : Vec d, matVecMul (1 : Mat d) y = y from Matrix.one_mulVec,
        map_neg, W, hy, Pi.neg_apply, vecDot_neg_left]
    have hright : (∫ y in Q, vecDot (G y) (Φ y)) =
        ∫ y in Q, vecDot (W y) (Φ y) := by
      have h : (fun y ↦ vecDot (G y) (Φ y)) =ᵐ[volume.restrict Q]
          fun y ↦ vecDot ξ (Φ y) + vecDot (W y) (Φ y) := by
        filter_upwards [hG] with y hy
        rw [hy, vecDot_add_left]
      rw [integral_congr_ae h, integral_add (integrableOn_vecDot_of_memVectorL2 (memLp_const ξ) (Lp.memLp Φ))
        (integrableOn_vecDot_of_memVectorL2 (Lp.memLp W) (Lp.memLp Φ)), hconst, zero_add]
    exact hleft.trans (congrArg Neg.neg hright).symm
  change localHarmonicReplacement x i v =ᵐ[volume.restrict Q] _
  unfold localHarmonicReplacement
  dsimp only
  rw [local_harmonic_force_eq x i v]
  unfold solutionFun
  rw [← hw]
  filter_upwards [Lp.coeFn_neg (ZeroTraceSobolev.toL2 w)] with y hy
  change harmonicCubeFun M x i ω ξ y + (vecDot 0 y + ZeroTraceSobolev.toL2 (-w) y) = _
  rw [map_neg, hy, Pi.neg_apply, vecDot_zero_left, zero_add]
  change (vecDot ξ y + ZeroTraceSobolev.toL2 w y) + -ZeroTraceSobolev.toL2 w y = _
  ring

end AZCondensed.Maximal
