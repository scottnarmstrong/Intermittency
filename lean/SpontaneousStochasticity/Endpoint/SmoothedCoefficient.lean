module

public import SpontaneousStochasticity.Endpoint.KernelScale
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral

/-! # The modulus and gradient estimates for the smoothed coefficient -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory
open scoped ENNReal Convolution ContDiff

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integrable_shifted_kernel_mul (n : ℕ) {b : E → ℝ} (hb : Continuous b) (x : E) :
    Integrable (fun y => dyadicMollifier n y * b (x - y)) volume := by
  have hc : Continuous (fun y : E => dyadicMollifier n y * b (x - y)) :=
    (dyadicMollifier_contDiff n).continuous.mul (hb.comp (continuous_const.sub continuous_id))
  exact hc.integrable_of_hasCompactSupport (hasCompactSupport_dyadicMollifier n).mul_right

/-- Smoothing changes a coefficient by at most its modulus at the smoothing radius. -/
theorem norm_dyadicSmooth_sub_le (n : ℕ) {b : E → ℝ} (hb : Continuous b) (Ω : ℝ)
    (h : ∀ x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖b x - b y‖ ≤ Ω) (x : E) :
    ‖dyadicSmooth n b x - b x‖ ≤ Ω := by
  have ha := (dyadicMollifier_contDiff (d := d) n).continuous.integrable_of_hasCompactSupport
    (μ := volume) (hasCompactSupport_dyadicMollifier n)
  have he : b x = ∫ y : E, dyadicMollifier n y * b x ∂volume := by
    rw [integral_mul_const, integral_dyadicMollifier, one_mul]
  have hin : Integrable (fun y : E => dyadicMollifier n y * (b (x - y) - b x)) volume := by
    simp_rw [mul_sub]
    exact (integrable_shifted_kernel_mul n hb x).sub (ha.mul_const _)
  have hsub : dyadicSmooth n b x - b x =
      ∫ y : E, dyadicMollifier n y * (b (x - y) - b x) ∂volume := by
    simp_rw [mul_sub]
    rw [integral_sub (integrable_shifted_kernel_mul n hb x) (ha.mul_const _), ← he]
    rfl
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt (y : E) : ‖dyadicMollifier n y * (b (x - y) - b x)‖ ≤ dyadicMollifier n y * Ω := by
    rw [norm_mul, Real.norm_of_nonneg (dyadicMollifier_nonneg n y)]
    by_cases hy : ‖y‖ ≤ (2 : ℝ)⁻¹ ^ n
    · refine mul_le_mul_of_nonneg_left (h _ _ ?_) (dyadicMollifier_nonneg n y)
      rwa [sub_sub_cancel_left, norm_neg]
    · rw [dyadicMollifier_eq_zero n (le_of_not_ge hy), zero_mul, zero_mul]
  exact (integral_mono hin.norm (ha.mul_const Ω) hpt).trans_eq (by
    rw [integral_mul_const, integral_dyadicMollifier, one_mul])

/-- The spatial modulus survives convolution with a nonnegative unit-mass kernel. -/
theorem norm_dyadicSmooth_diff_le (l n : ℕ) {b : E → ℝ} (hb : Continuous b) (Ω : ℝ)
    (h : ∀ x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖b x - b y‖ ≤ Ω)
    {x y : E} (hxy : ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n) :
    ‖dyadicSmooth l b x - dyadicSmooth l b y‖ ≤ Ω := by
  have ha := (dyadicMollifier_contDiff (d := d) l).continuous.integrable_of_hasCompactSupport
    (μ := volume) (hasCompactSupport_dyadicMollifier l)
  have hi := (integrable_shifted_kernel_mul l hb x).sub (integrable_shifted_kernel_mul l hb y)
  simp only [dyadicSmooth, convolution_lsmul, smul_eq_mul]
  rw [← integral_sub (integrable_shifted_kernel_mul l hb x) (integrable_shifted_kernel_mul l hb y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hi.norm (ha.mul_const Ω) fun z => ?_).trans_eq ?_
  · change ‖dyadicMollifier l z * b (x - z) - dyadicMollifier l z * b (y - z)‖ ≤ _
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (dyadicMollifier_nonneg l z)]
    apply mul_le_mul_of_nonneg_left (h _ _ _) (dyadicMollifier_nonneg l z)
    convert hxy using 1
    abel
  · rw [integral_mul_const, integral_dyadicMollifier, one_mul]

private theorem fderiv_dyadicSmooth_real (n : ℕ) {b : E → ℝ} (hb : Continuous b)
    (x m : E) :
    fderiv ℝ (dyadicSmooth n b) x m =
      ∫ y : E, dyadicMollifierDeriv n m (x - y) * b y ∂volume := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hk : ContDiff ℝ 1 (dyadicMollifier n : E → ℝ) :=
    (dyadicMollifier_contDiff n).of_le (by simp)
  have hd := (hasCompactSupport_dyadicMollifier n).hasFDerivAt_convolution_right L
    (hb.locallyIntegrable (μ := volume)) hk x
  have hconv : dyadicSmooth n b = b ⋆[L, volume] dyadicMollifier n := by
    rw [dyadicSmooth, ← convolution_flip]
  rw [hconv, hd.fderiv, convolution_def]
  have hi : Integrable (fun y : E => L.precompR E (b y)
      (fderiv ℝ (dyadicMollifier n : E → ℝ) (x - y))) volume :=
    ((hasCompactSupport_dyadicMollifier n).fderiv ℝ).convolutionExists_right
      (L.precompR E) hb.locallyIntegrable (hk.continuous_fderiv one_ne_zero) x
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

/-- Kernel cancellation gains the coefficient modulus when one derivative
lands on the smoothed coefficient. -/
theorem norm_fderiv_dyadicSmooth_le (n : ℕ) {b : E → ℝ} (hb : Continuous b)
    (Ω : ℝ) (h : ∀ x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖b x - b y‖ ≤ Ω)
    (x m : E) :
    ‖fderiv ℝ (dyadicSmooth n b) x m‖ ≤
      ((2 : ℝ) ^ n * ∫ z : E, ‖dyadicMollifierDeriv 0 m z‖ ∂volume) * Ω := by
  let a := fun y : E => dyadicMollifierDeriv n m (x - y)
  have ha : Continuous a :=
    (dyadicMollifierDeriv_contDiff n m).continuous.comp (continuous_const.sub continuous_id)
  have hs : HasCompactSupport a :=
    (dyadicMollifierDeriv_hasCompactSupport n m).comp_homeomorph (Homeomorph.subLeft x)
  have hi : Integrable a volume := ha.integrable_of_hasCompactSupport hs
  have hc : ∫ y, a y ∂volume = 0 := by
    change (∫ y : E, dyadicMollifierDeriv n m (x - y) ∂volume) = _
    rw [integral_sub_left_eq_self, integral_dyadicMollifierDeriv]
  rw [fderiv_dyadicSmooth_real n hb]
  change ‖∫ y, a y * b y ∂volume‖ ≤ _
  have ht : (∫ y, a y * b y ∂volume) = ∫ y, a y * (b y - b x) ∂volume := by
    simp_rw [mul_sub]
    have hin : Integrable (fun y => a y * b y) volume :=
      (ha.mul hb).integrable_of_hasCompactSupport hs.mul_right
    rw [integral_sub hin (hi.mul_const _),
      integral_mul_const, hc, zero_mul, sub_zero]
  rw [ht]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hf : Integrable (fun y => a y * (b y - b x)) volume :=
    (ha.mul (hb.sub continuous_const)).integrable_of_hasCompactSupport
    (μ := volume) hs.mul_right
  refine (integral_mono hf.norm (hi.norm.mul_const Ω) fun y => ?_).trans_eq ?_
  · rw [norm_mul]
    by_cases hy : ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n
    · exact mul_le_mul_of_nonneg_left (h y x (by rwa [norm_sub_rev])) (norm_nonneg _)
    · have hzero : a y = 0 := dyadicMollifierDeriv_eq_zero n m (lt_of_not_ge hy)
      rw [hzero, norm_zero, zero_mul, zero_mul]
  · rw [integral_mul_const]
    change (∫ y : E, ‖dyadicMollifierDeriv n m (x - y)‖ ∂volume) * Ω = _
    rw [integral_sub_left_eq_self (f := fun z : E => ‖dyadicMollifierDeriv n m z‖),
      integral_norm_dyadicMollifierDeriv]

end SpontaneousStochasticity.Endpoint
