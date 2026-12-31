module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Potential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import AnomalousScaling.Root.Near.Radius

/-! # The two radial profiles of the shells

`bumpKernel` is the smooth radial kernel `φ` of the convolution, nonnegative and positive exactly
in the ball of radius `1/10`; `lapKernel = Δφ`, which is again radial. `spreadKernel` is the
continuous radial profile `β` which spreads one point of the noise over the ball of radius
`1/10`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions AnomalousScaling.Root
open scoped ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

theorem vecNorm_sq_eq_sum (x : Vec d) : vecNorm x ^ 2 = ∑ i, x i ^ 2 := by
  rw [vecNorm_sq_eq_vecNormSq]
  simp only [vecNormSq, vecDot, sq]

theorem vecNorm_neg (x : Vec d) : vecNorm (-x) = vecNorm x := by
  simp only [vecNorm, WithLp.toLp_neg, norm_neg]

theorem vecNorm_sub_rev (x y : Vec d) : vecNorm (x - y) = vecNorm (y - x) := by
  rw [← vecNorm_neg, neg_sub]

/-- The smooth radial kernel `φ`. -/
@[expose] noncomputable def bumpKernel (x : Vec d) : ℝ :=
  expNegInvGlue (1 / 100 - ∑ i, x i ^ 2)

theorem contDiff_bumpKernel : ContDiff ℝ ∞ (bumpKernel : Vec d → ℝ) :=
  expNegInvGlue.contDiff.comp
    (contDiff_const.sub (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ ℝ i).pow 2))

theorem bumpKernel_nonneg (x : Vec d) : 0 ≤ bumpKernel x := expNegInvGlue.nonneg _

theorem bumpKernel_eq_zero_iff (x : Vec d) : bumpKernel x = 0 ↔ 1 / 10 ≤ vecNorm x := by
  rw [bumpKernel, expNegInvGlue.zero_iff_nonpos, ← vecNorm_sq_eq_sum, sub_nonpos,
    show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, sq_le_sq₀ (by norm_num) (vecNorm_nonneg x)]

theorem isCompact_vecNorm_le (r : ℝ) : IsCompact {x : Vec d | vecNorm x ≤ r} := by
  refine (isCompact_closedBall (0 : Vec d) r).of_isClosed_subset
    (isClosed_le rootNear_continuous_vecNorm continuous_const) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact (ShellField.norm_vec_le_vecNorm x).trans hx

theorem tsupport_bumpKernel_subset :
    tsupport (bumpKernel : Vec d → ℝ) ⊆ {x | vecNorm x ≤ 1 / 10} :=
  closure_minimal (fun x hx ↦ not_lt.1 fun h ↦ hx ((bumpKernel_eq_zero_iff x).2 h.le))
    (isCompact_vecNorm_le _).isClosed

theorem hasCompactSupport_bumpKernel : HasCompactSupport (bumpKernel : Vec d → ℝ) :=
  (isCompact_vecNorm_le _).of_isClosed_subset (isClosed_tsupport _) tsupport_bumpKernel_subset

private theorem coordDeriv_comp_sum (g : ℝ → ℝ) (hg : Differentiable ℝ g) (c : Fin d) (x : Vec d) :
    coordDeriv c (fun y ↦ g (1 / 100 - ∑ i, y i ^ 2)) x =
      deriv g (1 / 100 - ∑ i, x i ^ 2) * (-(2 * x c)) := by
  have h1 : HasFDerivAt (fun y : Vec d ↦ 1 / 100 - ∑ i, y i ^ 2)
      (-∑ i, (2 * x i) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) x := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).const_sub _
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2
  have h2 : HasFDerivAt (fun y : Vec d ↦ g (1 / 100 - ∑ i, y i ^ 2)) _ x :=
    (hg _).hasDerivAt.comp_hasFDerivAt x h1
  rw [coordDeriv, h2.fderiv]
  simp [Pi.single_apply]

/-- The Laplacian `Δφ` of the kernel. -/
@[expose] noncomputable def lapKernel (x : Vec d) : ℝ :=
  ∑ c, coordDeriv c (coordDeriv c bumpKernel) x

theorem contDiff_lapKernel : ContDiff ℝ ∞ (lapKernel : Vec d → ℝ) :=
  ContDiff.sum fun c _ ↦ contDiff_coordDeriv (contDiff_coordDeriv contDiff_bumpKernel c) c

theorem tsupport_lapKernel_subset :
    tsupport (lapKernel : Vec d → ℝ) ⊆ {x | vecNorm x ≤ 1 / 10} := by
  refine closure_minimal (fun x hx ↦ ?_) (isCompact_vecNorm_le _).isClosed
  by_contra h
  refine hx (Finset.sum_eq_zero fun c _ ↦ image_eq_zero_of_notMem_tsupport fun hc ↦ h ?_)
  exact tsupport_bumpKernel_subset
    (tsupport_coordDeriv_subset _ c (tsupport_coordDeriv_subset _ c hc))

theorem hasCompactSupport_lapKernel : HasCompactSupport (lapKernel : Vec d → ℝ) :=
  (isCompact_vecNorm_le _).of_isClosed_subset (isClosed_tsupport _) tsupport_lapKernel_subset

/-- The Laplacian of the radial kernel is radial. -/
theorem lapKernel_radial {x y : Vec d} (h : vecNorm x = vecNorm y) : lapKernel x = lapKernel y := by
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hg' : ContDiff ℝ ∞ (deriv expNegInvGlue) := (contDiff_infty_iff_deriv.1 hg).2
  have h1 (c : Fin d) : coordDeriv c (bumpKernel : Vec d → ℝ) =
      fun x ↦ deriv expNegInvGlue (1 / 100 - ∑ i, x i ^ 2) * (-(2 * x c)) :=
    funext fun x ↦ coordDeriv_comp_sum _ (hg.differentiable (by simp)) c x
  have h2 (x : Vec d) : lapKernel x =
      deriv (deriv expNegInvGlue) (1 / 100 - vecNorm x ^ 2) * (4 * vecNorm x ^ 2) -
        2 * d * deriv expNegInvGlue (1 / 100 - vecNorm x ^ 2) := by
    have h3 (c : Fin d) : coordDeriv c (coordDeriv c bumpKernel) x =
        deriv (deriv expNegInvGlue) (1 / 100 - ∑ i, x i ^ 2) * (4 * x c ^ 2) -
          2 * deriv expNegInvGlue (1 / 100 - ∑ i, x i ^ 2) := by
      have hf : ContDiff ℝ ∞ fun x : Vec d ↦ deriv expNegInvGlue (1 / 100 - ∑ i, x i ^ 2) :=
        hg'.comp (contDiff_const.sub (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ ℝ i).pow 2))
      have hp : HasFDerivAt (fun x : Vec d ↦ -(2 * x c))
          (-((2 : ℝ) • (ContinuousLinearMap.proj c : Vec d →L[ℝ] ℝ))) x :=
        ((hasFDerivAt_apply (𝕜 := ℝ) c x).const_mul 2).neg
      have h4 := coordDeriv_comp_sum _ (hg'.differentiable (by simp)) c x
      rw [coordDeriv] at h4
      rw [h1, coordDeriv, fderiv_fun_mul (hf.differentiable (by simp) x) hp.differentiableAt,
        hp.fderiv, add_apply, smul_apply, smul_apply, h4]
      simp
      ring
    simp only [lapKernel, h3, vecNorm_sq_eq_sum]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
    ring
  rw [h2, h2, h]

/-- The continuous radial profile `β(x) = max(0, 1 - 10|x|)`. -/
@[expose] noncomputable def spreadKernel (x : Vec d) : ℝ := max 0 (1 - 10 * vecNorm x)

theorem continuous_spreadKernel : Continuous (spreadKernel : Vec d → ℝ) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul rootNear_continuous_vecNorm))

theorem spreadKernel_nonneg (x : Vec d) : 0 ≤ spreadKernel x := le_max_left _ _

theorem spreadKernel_le_one (x : Vec d) : spreadKernel x ≤ 1 :=
  max_le zero_le_one (by linarith only [vecNorm_nonneg x])

theorem spreadKernel_eq_zero {x : Vec d} (hx : 1 / 10 ≤ vecNorm x) : spreadKernel x = 0 :=
  max_eq_left (by linarith only [hx])

theorem spreadKernel_radial {x y : Vec d} (h : vecNorm x = vecNorm y) :
    spreadKernel x = spreadKernel y := by
  rw [spreadKernel, spreadKernel, h]

end QuenchedIntermittency.ShellGrowth
