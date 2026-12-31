module

public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Absolute moments of the standard Gaussian

`sections/01-statements.tex:385` (`𝔤_p = 𝔼|√2 Z|^p = 2^p π^{-1/2} Γ((p+1)/2)`) and `11-law.tex:83`
(`𝔤_2 = 2`, `𝔼 Z⁴ = 3`). The integral is Mathlib's Gaussian–Gamma integral
`integral_rpow_mul_exp_neg_mul_rpow` against the density of `gaussianReal 0 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LagrangianIntermittency.Brownian

private theorem pdf_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * |x| ^ 2) := by
  rw [gaussianPDFReal_def, sq_abs]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private theorem integrable_comp_abs_of_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x ↦ f |x|) := by
  have h0 : IntegrableOn (fun x ↦ f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx ↦ by simp [abs_of_pos (show (0 : ℝ) < x from hx)])
      measurableSet_Ioi
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, h0⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using h0

private theorem integrableOn_Ioi (p : ℝ) (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) hp

private theorem integral_Ioi (p : ℝ) (hp : -1 < p) :
    ∫ x in Ioi (0 : ℝ), x ^ p * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
      (2 : ℝ) ^ ((p + 1) / 2 - 1) * Real.Gamma ((p + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p) (b := 1 / 2) two_pos hp
    (by norm_num)
  simp only [Real.rpow_two] at h
  rw [h, Real.rpow_sub_one (by norm_num), one_div, Real.inv_rpow (by norm_num), neg_div,
    Real.rpow_neg (by norm_num), inv_inv]
  ring

private theorem integrable_gaussianReal_iff {f : ℝ → ℝ} :
    Integrable f (gaussianReal 0 1) ↔ Integrable (fun x ↦ gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF]

private theorem abs_sqrt_two_mul_rpow (p x : ℝ) :
    |Real.sqrt 2 * x| ^ p = (2 : ℝ) ^ (p / 2) * |x| ^ p := by
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  ring_nf

private theorem integrand_eq (p x : ℝ) :
    gaussianPDFReal 0 1 x * |Real.sqrt 2 * x| ^ p =
      (Real.sqrt (2 * Real.pi))⁻¹ * (2 : ℝ) ^ (p / 2) *
        (fun t : ℝ ↦ t ^ p * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) |x| := by
  rw [pdf_eq, abs_sqrt_two_mul_rpow]
  ring

/-- `𝔤_p = 𝔼|√2 Z|^p = 2^p π^{-1/2} Γ((p+1)/2)` for a standard Gaussian `Z` and `p > -1`
(`01-statements.tex:385`), with integrability. -/
theorem llgauss_abs_moment (p : ℝ) (hp : -1 < p) :
    Integrable (fun z : ℝ ↦ |Real.sqrt 2 * z| ^ p) (gaussianReal 0 1) ∧
      ∫ z, |Real.sqrt 2 * z| ^ p ∂gaussianReal 0 1 = LagrangianIntermittency.gaussAbsMoment p := by
  have hint := integrable_comp_abs_of_Ioi (integrableOn_Ioi p hp)
  refine ⟨integrable_gaussianReal_iff.2 ?_, ?_⟩
  · simp_rw [integrand_eq]
    exact hint.const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, integrand_eq]
    rw [integral_const_mul, integral_comp_abs (f := fun t : ℝ ↦ t ^ p * Real.exp (-(1 / 2 : ℝ) * t ^ 2)),
      integral_Ioi p hp]
    have h1 : (2 : ℝ) ^ p =
        (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ ((p + 1) / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have h2 : (Real.sqrt (2 * Real.pi))⁻¹ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ := by
      rw [Real.sqrt_mul (by norm_num), mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num)]
    have h3 : 2 * (2 : ℝ) ^ ((p + 1) / 2 - 1) = (2 : ℝ) ^ ((p + 1) / 2) := by
      rw [Real.rpow_sub_one (by norm_num)]
      ring
    rw [LagrangianIntermittency.gaussAbsMoment, h1, h2, ← mul_assoc 2, h3]
    ring

/-- `𝔤_2 = 2` (`11-law.tex:83`). -/
theorem llgauss_gaussAbsMoment_two : LagrangianIntermittency.gaussAbsMoment 2 = 2 := by
  have h : Real.Gamma ((2 + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [LagrangianIntermittency.gaussAbsMoment, h, Real.rpow_two]
  field_simp

private theorem gaussAbsMoment_four : LagrangianIntermittency.gaussAbsMoment 4 = 12 := by
  have h : Real.Gamma ((4 + 1) / 2) = 3 * Real.sqrt Real.pi / 4 := by
    rw [show ((4 : ℝ) + 1) / 2 = 1 / 2 + 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [LagrangianIntermittency.gaussAbsMoment, h, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  field_simp
  norm_num

/-- The fourth moment of a standard Gaussian is `3` (`11-law.tex:83`), with integrability. -/
theorem llgauss_integral_pow_four :
    Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) ∧ ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
  obtain ⟨hi, he⟩ := llgauss_abs_moment 4 (by norm_num)
  have hz : ∀ z : ℝ, |Real.sqrt 2 * z| ^ (4 : ℝ) = 4 * z ^ 4 := fun z ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Even.pow_abs (by decide)]
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc (Real.sqrt 2 * z) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 * z ^ 4 := by ring
      _ = _ := by rw [h2]; norm_num
  simp_rw [hz] at hi he
  refine ⟨(hi.const_mul (1 / 4)).congr (ae_of_all _ fun z ↦ by ring), ?_⟩
  rw [integral_const_mul, gaussAbsMoment_four] at he
  linarith

/-- The fourth moment of `N(0, v)` is `3 v²`, with integrability. -/
theorem llgauss_integral_pow_four_gaussianReal (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 v) ∧
      ∫ z, z ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (Real.sqrt v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp
  have hm : Measurable (fun z : ℝ ↦ Real.sqrt v * z) := by fun_prop
  obtain ⟨hi, he⟩ := llgauss_integral_pow_four
  rw [hmap, integrable_map_measure (by fun_prop) hm.aemeasurable, integral_map hm.aemeasurable
    (by fun_prop)]
  have hz : ∀ z : ℝ, (Real.sqrt v * z) ^ 4 = (v : ℝ) ^ 2 * z ^ 4 := fun z ↦ by
    have h2 := Real.sq_sqrt (NNReal.coe_nonneg v)
    calc (Real.sqrt v * z) ^ 4 = (Real.sqrt v ^ 2) ^ 2 * z ^ 4 := by ring
      _ = _ := by rw [h2]
  simp_rw [Function.comp_def, hz]
  exact ⟨hi.const_mul _, by rw [integral_const_mul, he]; ring⟩

end LagrangianIntermittency.Brownian
