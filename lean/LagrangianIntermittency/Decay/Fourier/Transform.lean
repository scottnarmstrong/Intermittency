module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The time Fourier transform in the paper's normalization (Proposition 4.8, Step 1)

`sections/12-decay.tex:16-23` uses `ŵ(μ) = ∫_ℝ e^{−iμt} h(t) dt`, which is Mathlib's `𝓕 h (μ/2π)`.
For smooth compactly supported real `h`, Plancherel reads `∫ |ŵ|² dμ = 2π ∫ h² dt`; it is stated
for one function and, by Fubini, for a family `h(t, x)` integrated over a finite measure in `x`.
-/

public section

open MeasureTheory FourierTransform
open scoped ContDiff

namespace LagrangianIntermittency.Decay

/-- The time transform `ĥ(μ) = ∫_ℝ e^{−iμt} h(t) dt` of a real function. -/
@[expose] noncomputable def lldec1b_hat (h : ℝ → ℝ) (μ : ℝ) : ℂ :=
  ∫ t, Complex.exp (-(μ * t : ℝ) * Complex.I) * (h t : ℂ)

/-- `ĥ(μ) = 𝓕 h (μ / 2π)`. -/
theorem lldec1b_hat_eq_fourier (h : ℝ → ℝ) (μ : ℝ) :
    lldec1b_hat h μ = 𝓕 (fun t ↦ (h t : ℂ)) (μ / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [smul_eq_mul]
  congr 3
  push_cast
  field_simp

private theorem lldec1b_integrable_phase {h : ℝ → ℝ} (hh : Integrable h) (μ : ℝ) :
    Integrable fun t ↦ Complex.exp (-(μ * t : ℝ) * Complex.I) * (h t : ℂ) := by
  refine hh.ofReal.bdd_mul (c := 1)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- The time transform is additive on integrable functions. -/
theorem lldec1b_hat_add {h k : ℝ → ℝ} (hh : Integrable h) (hk : Integrable k) (μ : ℝ) :
    lldec1b_hat (fun t ↦ h t + k t) μ = lldec1b_hat h μ + lldec1b_hat k μ := by
  unfold lldec1b_hat
  rw [← integral_add (lldec1b_integrable_phase hh μ) (lldec1b_integrable_phase hk μ)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [Complex.ofReal_add, mul_add]

/-- `Re ĥ(μ) = ∫ cos(μt) h` and `Im ĥ(μ) = −∫ sin(μt) h`. -/
theorem lldec1b_hat_re_im {h : ℝ → ℝ} (hh : Integrable h) (μ : ℝ) :
    (lldec1b_hat h μ).re = ∫ t, h t * Real.cos (μ * t) ∧
      (lldec1b_hat h μ).im = ∫ t, -(h t * Real.sin (μ * t)) := by
  have hi := lldec1b_integrable_phase hh μ
  constructor
  · refine (integral_re hi).symm.trans (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    change (Complex.exp (-(μ * t : ℝ) * Complex.I) * (h t : ℂ)).re = _
    rw [← Complex.ofReal_neg, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg]
  · refine (integral_im hi).symm.trans (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    change (Complex.exp (-(μ * t : ℝ) * Complex.I) * (h t : ℂ)).im = _
    rw [← Complex.ofReal_neg, mul_comm, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg, mul_neg]

/-- **Plancherel** in the paper's normalization: `∫ |ĥ(μ)|² dμ = 2π ∫ h²`. -/
theorem lldec1b_plancherel_scalar {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Integrable (fun μ ↦ ‖lldec1b_hat h μ‖ ^ 2) ∧
      ∫ μ, ‖lldec1b_hat h μ‖ ^ 2 = 2 * Real.pi * ∫ t, h t ^ 2 := by
  have hHc : HasCompactSupport fun t ↦ (h t : ℂ) := hc.comp_left Complex.ofReal_zero
  have hHs : ContDiff ℝ ∞ fun t ↦ (h t : ℂ) := Complex.ofRealCLM.contDiff.comp hh
  set S := hHc.toSchwartzMap hHs
  have e (μ : ℝ) : lldec1b_hat h μ = 𝓕 S (μ / (2 * Real.pi)) := by
    rw [lldec1b_hat_eq_fourier, SchwartzMap.fourier_coe]
    rfl
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hi : Integrable fun ξ ↦ ‖𝓕 S ξ‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (𝓕 S).continuous.aestronglyMeasurable).1 ((𝓕 S).memLp 2)
  simp only [e]
  refine ⟨hi.comp_div hpi, ?_⟩
  rw [Measure.integral_comp_div (fun ξ ↦ ‖𝓕 S ξ‖ ^ 2), SchwartzMap.integral_norm_sq_fourier,
    abs_of_pos (by positivity), smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change ‖(h t : ℂ)‖ ^ 2 = h t ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `(h')^(μ) = iμ ĥ(μ)`. -/
theorem lldec1b_hat_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (μ : ℝ) :
    lldec1b_hat (deriv h) μ = Complex.I * μ * lldec1b_hat h μ := by
  have hd : deriv (fun t ↦ (h t : ℂ)) = fun t ↦ ((deriv h t : ℝ) : ℂ) :=
    funext fun t ↦ ((hh.differentiable one_ne_zero t).hasDerivAt.ofReal_comp).deriv
  have h1 : Integrable fun t ↦ (h t : ℂ) :=
    (hh.continuous.integrable_of_hasCompactSupport hc).ofReal
  have h2 : Integrable (deriv fun t ↦ (h t : ℂ)) := by
    rw [hd]
    exact ((hh.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).ofReal
  have key := congrFun (Real.fourier_deriv h1
    (fun t ↦ (hh.differentiable one_ne_zero t).hasDerivAt.ofReal_comp.differentiableAt) h2)
    (μ / (2 * Real.pi))
  rw [hd] at key
  rw [lldec1b_hat_eq_fourier, lldec1b_hat_eq_fourier, key, smul_eq_mul]
  congr 1
  push_cast
  field_simp

/-- `(μ, x) ↦ ĥ(·, x)(μ)` is jointly measurable. -/
theorem lldec1b_measurable_hat {α : Type*} [MeasurableSpace α] {h : ℝ → α → ℝ}
    (hm : Measurable (Function.uncurry h)) :
    Measurable fun p : ℝ × α ↦ lldec1b_hat (fun t ↦ h t p.2) p.1 := by
  have h' : Measurable fun q : (ℝ × α) × ℝ ↦
      Complex.exp (-(q.1.1 * q.2 : ℝ) * Complex.I) * (h q.2 q.1.2 : ℂ) :=
    (by fun_prop : Measurable fun q : (ℝ × α) × ℝ ↦
      Complex.exp (-(q.1.1 * q.2 : ℝ) * Complex.I)).mul
      (Complex.measurable_ofReal.comp
        (hm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  exact (h'.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- **Plancherel for a family** `h(t, x)`, integrated over a finite measure in `x`. -/
theorem lldec1b_plancherel_prod {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {h : ℝ → α → ℝ} (hm : Measurable (Function.uncurry h))
    (hs : ∀ x, ContDiff ℝ ∞ fun t ↦ h t x) (hc : ∀ x, HasCompactSupport fun t ↦ h t x) {B : ℝ}
    (hB : ∀ x, ∫ t, h t x ^ 2 ≤ B) :
    Integrable (fun p : ℝ × α ↦ ‖lldec1b_hat (fun t ↦ h t p.2) p.1‖ ^ 2) (volume.prod ν) ∧
      ∫ μ, ∫ x, ‖lldec1b_hat (fun t ↦ h t x) μ‖ ^ 2 ∂ν =
        2 * Real.pi * ∫ x, (∫ t, h t x ^ 2) ∂ν := by
  have hmeas := (lldec1b_measurable_hat hm).norm.pow_const 2
  have hx (x : α) := lldec1b_plancherel_scalar (hs x) (hc x)
  have hint : Integrable (fun p : ℝ × α ↦ ‖lldec1b_hat (fun t ↦ h t p.2) p.1‖ ^ 2)
      (volume.prod ν) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2
      ⟨ae_of_all _ fun x ↦ (hx x).1, ?_⟩
    refine Integrable.of_bound
      hmeas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable (2 * Real.pi * B)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [norm_pow, norm_norm]
    rw [(hx x).2]
    exact mul_le_mul_of_nonneg_left (hB x) (by positivity)
  refine ⟨hint, ?_⟩
  rw [integral_integral_swap hint, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (hx x).2)

end LagrangianIntermittency.Decay
