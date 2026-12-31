module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShell
import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Prelim.Shared.OrthogonalReflection
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The profile of one isolated point

An isolated point of the noise with the skew mark `E` at the origin gives the potential
`A φ̃ E` with `φ̃ = φ * β`. This is a smooth radial function, nonnegative, positive at the origin
and supported in the ball of radius `1/5`: a profile for `exists_bump_direction`. Its Laplacian is
`Δφ * β`, and no partial derivative of the Laplacian vanishes identically. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions AnomalousScaling
open scoped ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The profile `φ̃ = φ * β`. -/
@[expose] noncomputable def smoothProfile : Vec d → ℝ := mollify bumpKernel spreadKernel

/-- The Laplacian `Δφ * β` of the profile. -/
@[expose] noncomputable def lapProfile : Vec d → ℝ := mollify lapKernel spreadKernel

theorem contDiff_smoothProfile : ContDiff ℝ ∞ (smoothProfile : Vec d → ℝ) :=
  contDiff_mollify contDiff_bumpKernel hasCompactSupport_bumpKernel continuous_spreadKernel

theorem contDiff_lapProfile : ContDiff ℝ ∞ (lapProfile : Vec d → ℝ) :=
  contDiff_mollify contDiff_lapKernel hasCompactSupport_lapKernel continuous_spreadKernel

private theorem mollify_spread_eq_zero {ψ : Vec d → ℝ}
    (hψ : ∀ t, 1 / 10 < vecNorm t → ψ t = 0) {x : Vec d} (hx : 1 / 5 ≤ vecNorm x) :
    mollify ψ spreadKernel x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  change ψ t * spreadKernel (x - t) = 0
  rcases le_or_gt (vecNorm t) (1 / 10) with ht | ht
  · have h := TwoLevel.chain_vecNorm_add_le t (x - t)
    rw [add_sub_cancel] at h
    rw [spreadKernel_eq_zero (by linarith only [h, hx, ht]), mul_zero]
  · rw [hψ t ht, zero_mul]

theorem smoothProfile_eq_zero {x : Vec d} (hx : 1 / 5 ≤ vecNorm x) : smoothProfile x = 0 :=
  mollify_spread_eq_zero (fun t ht ↦ (bumpKernel_eq_zero_iff t).2 ht.le) hx

theorem lapProfile_eq_zero {x : Vec d} (hx : 1 / 5 ≤ vecNorm x) : lapProfile x = 0 :=
  mollify_spread_eq_zero (fun _ ht ↦ lapKernel_eq_zero (not_le.2 ht)) hx

theorem smoothProfile_nonneg (x : Vec d) : 0 ≤ smoothProfile x :=
  integral_nonneg fun _ ↦ mul_nonneg (bumpKernel_nonneg _) (spreadKernel_nonneg _)

private theorem vecNorm_zero' : vecNorm (0 : Vec d) = 0 := by
  simp [vecNorm]

theorem smoothProfile_zero_pos : 0 < smoothProfile (0 : Vec d) := by
  have hc : Continuous fun t : Vec d ↦ bumpKernel t * spreadKernel (0 - t) :=
    contDiff_bumpKernel.continuous.mul
      (continuous_spreadKernel.comp (continuous_const.sub continuous_id))
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_bumpKernel.mul_right
    (fun _ ↦ mul_nonneg (bumpKernel_nonneg _) (spreadKernel_nonneg _)) (x := 0) ?_
  refine mul_ne_zero (fun h ↦ ?_) ?_
  · rw [bumpKernel_eq_zero_iff, vecNorm_zero'] at h
    norm_num at h
  · rw [sub_zero, spreadKernel, vecNorm_zero']
    norm_num

theorem smoothProfile_radial {x y : Vec d} (h : vecNorm x = vecNorm y) :
    smoothProfile x = smoothProfile y := by
  have hsq : x ⬝ᵥ x = y ⬝ᵥ y := by
    have := congrArg (· ^ 2) h
    simpa only [vecNorm_sq_eq_sum, dotProduct, ← sq] using this
  obtain ⟨R, hR⟩ := Fresh.exists_orthogonalGroup_mulVec_eq x y hsq
  have hrad (u v : Vec d) (huv : vecNorm u = vecNorm v) : bumpKernel u = bumpKernel v := by
    rw [bumpKernel, bumpKernel, ← vecNorm_sq_eq_sum, ← vecNorm_sq_eq_sum, huv]
  have h1 := mollify_rotate hrad R.2 spreadKernel x
  rw [show matVecMul R.1 x = y from hR] at h1
  rw [smoothProfile, ← h1]
  congr 1
  funext u
  exact spreadKernel_radial (vecNorm_matVecMul_orthogonal R.2 u).symm

theorem sum_coordDeriv_smoothProfile (x : Vec d) :
    ∑ c, coordDeriv c (coordDeriv c smoothProfile) x = lapProfile x := by
  have h (c : Fin d) : coordDeriv c (coordDeriv c (smoothProfile : Vec d → ℝ)) =
      mollify (coordDeriv c (coordDeriv c bumpKernel)) spreadKernel := by
    rw [smoothProfile, coordDeriv_mollify contDiff_bumpKernel hasCompactSupport_bumpKernel
        continuous_spreadKernel,
      coordDeriv_mollify (contDiff_coordDeriv contDiff_bumpKernel c)
        (hasCompactSupport_coordDeriv hasCompactSupport_bumpKernel c) continuous_spreadKernel]
  simp only [h, lapProfile, mollify]
  rw [← integral_finsetSum _ fun c _ ↦ integrable_mollify
    (contDiff_coordDeriv (contDiff_coordDeriv contDiff_bumpKernel c) c).continuous
    (hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hasCompactSupport_bumpKernel c) c)
    continuous_spreadKernel x]
  simp only [← Finset.sum_mul]
  rfl

private theorem hasCompactSupport_of_vecNorm {f : Vec d → ℝ} {r : ℝ}
    (hf : ∀ x, r ≤ vecNorm x → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_vecNorm_le r) fun x hx ↦ hf x (not_le.1 hx).le

/-- A smooth function which vanishes far out and does not depend on one of the coordinates is
zero. -/
private theorem eq_zero_of_coordDeriv {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ}
    (hr : ∀ x, r ≤ vecNorm x → f x = 0) (c : Fin d) (h : ∀ x, coordDeriv c f x = 0) (x : Vec d) :
    f x = 0 := by
  let g (t : ℝ) : ℝ := f (x + t • (Pi.single c 1 : Vec d))
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (Pi.single c 1 : Vec d)) (Pi.single c 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (Pi.single c 1 : Vec d)).const_add x
    have h2 := (hf.differentiable (by simp) (x + t • (Pi.single c 1 : Vec d))).hasFDerivAt
      |>.comp_hasDerivAt t h1
    rwa [show fderiv ℝ f (x + t • (Pi.single c 1 : Vec d)) (Pi.single c 1) = 0 from h _] at h2
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) 0 (r - x c)
  have h0 : g 0 = f x := by simp [g]
  rw [← h0, hconst]
  refine hr _ ((le_abs_self r).trans ?_)
  have h3 := (norm_le_pi_norm (x + (r - x c) • (Pi.single c 1 : Vec d)) c).trans
    (ShellField.norm_vec_le_vecNorm _)
  simpa using h3

/-- No partial derivative of the Laplacian of the profile vanishes identically. -/
theorem exists_coordDeriv_lapProfile_ne_zero (c : Fin d) :
    ∃ x : Vec d, coordDeriv c lapProfile x ≠ 0 := by
  by_contra! h
  have hL := eq_zero_of_coordDeriv contDiff_lapProfile (fun _ ↦ lapProfile_eq_zero) c h
  set f : Vec d → ℝ := smoothProfile
  have hf : ContDiff ℝ ∞ f := contDiff_smoothProfile
  have hfc : HasCompactSupport f := hasCompactSupport_of_vecNorm fun _ ↦ smoothProfile_eq_zero
  have h1 (e : Fin d) := contDiff_coordDeriv hf e
  have h2 (e : Fin d) := contDiff_coordDeriv (h1 e) e
  have hparts (e : Fin d) : ∫ x, f x * coordDeriv e (coordDeriv e f) x =
      -∫ x, coordDeriv e f x * coordDeriv e f x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((h1 e).continuous.mul (h1 e).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_coordDeriv hfc e).mul_right)
      ((hf.continuous.mul (h2 e).continuous).integrable_of_hasCompactSupport hfc.mul_right)
      ((hf.continuous.mul (h1 e).continuous).integrable_of_hasCompactSupport hfc.mul_right)
      (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ (h1 e).differentiable (by simp) x)
  have hsum : ∑ e, ∫ x, coordDeriv e f x * coordDeriv e f x = 0 := by
    have h3 : ∑ e, ∫ x, f x * coordDeriv e (coordDeriv e f) x = 0 := by
      rw [← integral_finsetSum (f := fun e x ↦ f x * coordDeriv e (coordDeriv e f) x) _ fun e _ ↦
        (hf.continuous.mul (h2 e).continuous).integrable_of_hasCompactSupport hfc.mul_right]
      simp only [← Finset.mul_sum, f, sum_coordDeriv_smoothProfile, hL, mul_zero, integral_zero]
    simp only [hparts, Finset.sum_neg_distrib] at h3
    exact neg_eq_zero.1 h3
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
    integral_nonneg fun x ↦ mul_self_nonneg _).1 hsum c (Finset.mem_univ c)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg _)
    (((h1 c).continuous.mul (h1 c).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_coordDeriv hfc c).mul_right)).1 hzero
  have hall := (Continuous.ae_eq_iff_eq volume ((h1 c).continuous.mul (h1 c).continuous)
    continuous_const).1 hae
  refine smoothProfile_zero_pos.ne' (eq_zero_of_coordDeriv hf (fun _ ↦ smoothProfile_eq_zero) c
    (fun x ↦ mul_self_eq_zero.1 (congrFun hall x)) (0 : Vec d))

end QuenchedIntermittency.ShellGrowth
