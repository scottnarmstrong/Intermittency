module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic

/-! # Complex extension of bounded operators in Hilbert coordinates -/

public section

namespace SpontaneousStochasticity.Twoform

open scoped ENNReal lp ComplexConjugate

variable {ι : Type*}

private noncomputable def twoform_lpMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hT : ∀ a, ‖T a‖ ≤ ‖a‖) : ℓ²(ι, E) →L[ℝ] ℓ²(ι, F) :=
  let map : ℓ²(ι, E) →ₗ[ℝ] ℓ²(ι, F) :=
    { toFun := fun x => ⟨fun i => T (x i), (lp.memℓp x).mono' fun i => hT (x i)⟩
      map_add' := fun x y => lp.ext (funext fun i => T.map_add (x i) (y i))
      map_smul' := fun c x => lp.ext (funext fun i => T.map_smul c (x i)) }
  map.mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i => hT (x i)

/-- The real coordinate embedding into complex square-summable sequences. -/
noncomputable def twoform_lpOfReal : ℓ²(ι, ℝ) →L[ℝ] ℓ²(ι, ℂ) :=
  twoform_lpMap Complex.ofRealCLM fun x => (Complex.norm_real x).le

/-- Coordinatewise real part on complex square-summable sequences. -/
noncomputable def twoform_lpRe : ℓ²(ι, ℂ) →L[ℝ] ℓ²(ι, ℝ) :=
  twoform_lpMap Complex.reCLM fun z => by simpa only [Real.norm_eq_abs, Complex.reCLM_apply] using Complex.abs_re_le_norm z

/-- Coordinatewise imaginary part on complex square-summable sequences. -/
noncomputable def twoform_lpIm : ℓ²(ι, ℂ) →L[ℝ] ℓ²(ι, ℝ) :=
  twoform_lpMap Complex.imCLM fun z => by simpa only [Real.norm_eq_abs, Complex.imCLM_apply] using Complex.abs_im_le_norm z

@[simp] theorem twoform_lpOfReal_apply (x : ℓ²(ι, ℝ)) (i : ι) :
    (twoform_lpOfReal x) i = (x i : ℂ) := by
  unfold twoform_lpOfReal twoform_lpMap
  rfl

@[simp] theorem twoform_lpRe_apply (x : ℓ²(ι, ℂ)) (i : ι) :
    (twoform_lpRe x) i = (x i).re := by
  unfold twoform_lpRe twoform_lpMap
  rfl

@[simp] theorem twoform_lpIm_apply (x : ℓ²(ι, ℂ)) (i : ι) :
    (twoform_lpIm x) i = (x i).im := by
  unfold twoform_lpIm twoform_lpMap
  rfl

theorem twoform_lpRe_ofReal (x : ℓ²(ι, ℝ)) : twoform_lpRe (twoform_lpOfReal x) = x := by
  exact lp.ext (funext fun i => by simp)

theorem twoform_lpIm_ofReal (x : ℓ²(ι, ℝ)) : twoform_lpIm (twoform_lpOfReal x) = 0 := by
  exact lp.ext (funext fun i => by simp)

theorem twoform_lpOfReal_add_mul_I (z : ℓ²(ι, ℂ)) :
    twoform_lpOfReal (twoform_lpRe z) + Complex.I • twoform_lpOfReal (twoform_lpIm z) = z := by
  apply lp.ext
  funext i
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    twoform_lpOfReal_apply, twoform_lpRe_apply, twoform_lpIm_apply]
  rw [mul_comm Complex.I, Complex.re_add_im]

private theorem twoform_lpRe_smul (c : ℂ) (z : ℓ²(ι, ℂ)) :
    twoform_lpRe (c • z) = c.re • twoform_lpRe z - c.im • twoform_lpIm z := by
  apply lp.ext
  funext i
  simp only [twoform_lpRe_apply, twoform_lpIm_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Complex.mul_re]

private theorem twoform_lpIm_smul (c : ℂ) (z : ℓ²(ι, ℂ)) :
    twoform_lpIm (c • z) = c.re • twoform_lpIm z + c.im • twoform_lpRe z := by
  apply lp.ext
  funext i
  simp only [twoform_lpRe_apply, twoform_lpIm_apply, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Complex.mul_im]

/-- The extension of a real bounded operator in the same Hilbert coordinates. -/
noncomputable def twoform_complexify
    (T : ℓ²(ι, ℝ) →L[ℝ] ℓ²(ι, ℝ)) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  let A : ℓ²(ι, ℂ) →ₗ[ℂ] ℓ²(ι, ℂ) :=
    { toFun := fun z => twoform_lpOfReal (T (twoform_lpRe z)) +
        Complex.I • twoform_lpOfReal (T (twoform_lpIm z))
      map_add' := fun z w => by
        simp only [map_add, smul_add]
        abel
      map_smul' := fun c z => by
        apply lp.ext
        funext i
        simp only [RingHom.id_apply, twoform_lpRe_smul, twoform_lpIm_smul, map_add, map_sub,
          map_smul, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply, twoform_lpOfReal_apply, RCLike.real_smul_eq_coe_mul,
          RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]
        apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im] <;> ring }
  A.mkContinuous (2 * ‖T‖) fun z => by
    have hc (x : ℓ²(ι, ℝ)) : ‖twoform_lpOfReal x‖ ≤ ‖x‖ :=
      lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i => by simp only [twoform_lpOfReal_apply, Complex.norm_real, le_refl]
    have hr : ‖twoform_lpRe z‖ ≤ ‖z‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i =>
      by simpa only [twoform_lpRe_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm (z i)
    have hi : ‖twoform_lpIm z‖ ≤ ‖z‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i =>
      by simpa only [twoform_lpIm_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm (z i)
    have h₁ := (hc (T (twoform_lpRe z))).trans ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))
    have h₂ := (hc (T (twoform_lpIm z))).trans ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))
    apply (norm_add_le _ _).trans
    rw [norm_smul, Complex.norm_I, one_mul, two_mul, add_mul]
    exact add_le_add h₁ h₂

theorem twoform_complexify_apply (T : ℓ²(ι, ℝ) →L[ℝ] ℓ²(ι, ℝ)) (z : ℓ²(ι, ℂ)) :
    twoform_complexify T z = twoform_lpOfReal (T (twoform_lpRe z)) +
      Complex.I • twoform_lpOfReal (T (twoform_lpIm z)) := by
  unfold twoform_complexify
  rfl

theorem twoform_complexify_ofReal (T : ℓ²(ι, ℝ) →L[ℝ] ℓ²(ι, ℝ)) (z : ℓ²(ι, ℝ)) :
    twoform_complexify T (twoform_lpOfReal z) = twoform_lpOfReal (T z) := by
  simp only [twoform_complexify_apply, twoform_lpRe_ofReal, twoform_lpIm_ofReal, map_zero, smul_zero, add_zero]

theorem twoform_complexify_comp (T U : ℓ²(ι, ℝ) →L[ℝ] ℓ²(ι, ℝ)) :
    twoform_complexify (T.comp U) = (twoform_complexify T).comp (twoform_complexify U) := by
  ext z : 1
  rw [ContinuousLinearMap.comp_apply, twoform_complexify_apply, twoform_complexify_apply]
  simp only [twoform_complexify_apply, map_add, twoform_lpRe_smul, twoform_lpIm_smul,
    twoform_lpRe_ofReal, twoform_lpIm_ofReal, Complex.I_re, Complex.I_im, zero_smul, one_smul,
    zero_add, sub_zero, add_zero, ContinuousLinearMap.comp_apply]

end SpontaneousStochasticity.Twoform
