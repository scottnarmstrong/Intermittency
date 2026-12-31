module

public import MatrixChaos.Composition.Signed.Cond.Smoothing
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # The Gaussian smoothing as a convolution with the Gaussian density

`sections/11-pf-comparisons.tex:46`: `𝖯_τ h (y) = E[h(y + τ^{1/2} Z)]` is the convolution of `h`
with the density of `𝒩(0, τ Id)`. The density of the image of the standard Gaussian under `z ↦ σ z`
is identified through characteristic functions.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The density `(2π σ²)^{-d/2} exp(-|v|²/(2σ²))` of `𝒩(0, σ² Id)`. -/
@[expose] noncomputable def gaussKernel (σ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2))

theorem gaussKernel_nonneg (σ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ gaussKernel σ v :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

theorem continuous_gaussKernel (σ : ℝ) : Continuous (gaussKernel (d := d) σ) := by
  unfold gaussKernel
  fun_prop

/-- `v ↦ exp(-b|v|² + ⟨w, v⟩)` is integrable for `b > 0`. -/
theorem integrable_exp_neg_mul_sq_norm_add {b : ℝ} (hb : 0 < b) (w : EuclideanSpace ℝ (Fin d)) :
    Integrable fun v : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖v‖ ^ 2 + inner ℝ w v) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb) 1 w).norm
  refine h.congr (ae_of_all _ fun v => ?_)
  show ‖Complex.exp _‖ = _
  rw [Complex.norm_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, ← Complex.ofReal_pow]
  ring_nf

theorem integrable_gaussKernel {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussKernel (d := d) σ) := by
  have := (integrable_exp_neg_mul_sq_norm_add (d := d) (b := 1 / (2 * σ ^ 2)) (by positivity) 0).const_mul
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))
  refine this.congr (ae_of_all _ fun v => ?_)
  simp only [gaussKernel, inner_zero_left, add_zero]
  congr 2
  field_simp

/-- The image of the standard Gaussian under `z ↦ σ z` has density `gaussKernel σ`. -/
theorem map_smul_stdGaussian {σ : ℝ} (hσ : 0 < σ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => σ • z) =
      volume.withDensity fun v => ENNReal.ofReal (gaussKernel σ v) := by
  have hf : Measurable fun v : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (gaussKernel σ v) :=
    (continuous_gaussKernel σ).measurable.ennreal_ofReal
  have : IsFiniteMeasure (volume.withDensity fun v : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (gaussKernel σ v)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (integrable_gaussKernel hσ).lintegral_lt_top⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hb : 0 < ((1 / (2 * σ ^ 2) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  rw [charFun_map_smul, charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have key := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (Complex.I : ℂ) t
  rw [finrank_euclideanSpace, Fintype.card_fin] at key
  set c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) with hc
  have e1 : ∀ v : EuclideanSpace ℝ (Fin d), (ENNReal.ofReal (gaussKernel σ v)).toReal •
      Complex.exp (inner ℝ v t * Complex.I) =
      c • Complex.exp (-((1 / (2 * σ ^ 2) : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * inner ℝ t v) := by
    intro v
    rw [ENNReal.toReal_ofReal (gaussKernel_nonneg _ _), gaussKernel, Complex.real_smul,
      Complex.real_smul, ← hc, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    rw [real_inner_comm]
    push_cast
    ring
  simp_rw [e1]
  rw [integral_smul, key, Complex.real_smul, hc]
  have h2 : (Real.pi : ℂ) / ((1 / (2 * σ ^ 2) : ℝ) : ℂ) = ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hr : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have h3 : ((((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) : ℝ)) : ℂ) *
      ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) ^ ((d : ℂ) / 2) = 1 := by
    rw [Complex.ofReal_cpow hr.le, ← Complex.cpow_add _ _ (by exact_mod_cast hr.ne')]
    push_cast
    ring_nf
    exact Complex.cpow_zero _
  rw [h2, ← mul_assoc, h3, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  congr 1
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- `𝖯_σ h (y) = ∫ h(x) k_σ(x - y) dx` for continuous `h`. -/
theorem gaussSmooth_eq_integral {σ : ℝ} (hσ : 0 < σ) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous h) (y : EuclideanSpace ℝ (Fin d)) :
    gaussSmooth h σ y = ∫ x, h x * gaussKernel σ (x - y) := by
  have hf : Measurable fun v : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (gaussKernel σ v) :=
    (continuous_gaussKernel σ).measurable.ennreal_ofReal
  have h1 : gaussSmooth h σ y = ∫ w, h (y + w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun z => σ • z) := by
    symm
    refine (integral_map (φ := fun z : EuclideanSpace ℝ (Fin d) => σ • z)
      (f := fun w => h (y + w)) (by fun_prop)
      (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
  rw [h1, map_smul_stdGaussian hσ,
    integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gaussKernel_nonneg _ _), smul_eq_mul]
  rw [← integral_add_left_eq_self (μ := volume) (fun x => h x * gaussKernel σ (x - y)) y]
  simp [mul_comm]

end MatrixChaos
