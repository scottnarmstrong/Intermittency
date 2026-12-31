module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import IntermittentField.Second.Spectrum.Posdef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Integrability of a nonnegative Fourier transform

If the cosine transform of a continuous compactly supported function on `ℝ^d` is nonnegative, it is
integrable. This is what `sections/10-second.tex:94,98` uses of Bochner's identity
`∫ tr K̂ = (2π)^d tr 𝖪(0)`; the identity itself is not proved here.
-/

public section

open MeasureTheory Complex

namespace IntermittentField

variable {d : ℕ}

/-- The Fourier transform of the Gaussian `e^{-(ε/2)|p|²}` in `ℝ^d`, in its cosine form. -/
theorem sospec_gauss_ft {ε : ℝ} (hε : 0 < ε) (z : Fin d → ℝ) :
    ∫ p : Fin d → ℝ, Real.cos (p ⬝ᵥ z) * Real.exp (-(ε / 2) * (p ⬝ᵥ p)) =
      Real.sqrt (2 * Real.pi / ε) ^ d * Real.exp (-(z ⬝ᵥ z) / (2 * ε)) := by
  have hb : (0 : ℝ) < ((ε / 2 : ℝ) : ℂ).re := by simpa using hε
  have h1 : ∀ x : ℝ, ∫ p : ℝ, cexp (I * (-(x : ℂ)) * p) * cexp (-((ε / 2 : ℝ) : ℂ) * (p : ℂ) ^ 2) =
      ((Real.sqrt (2 * Real.pi / ε) * Real.exp (-x ^ 2 / (2 * ε)) : ℝ) : ℂ) := by
    intro x
    rw [fourierIntegral_gaussian hb (-(x : ℂ))]
    have e1 : ((Real.pi : ℂ) / ((ε / 2 : ℝ) : ℂ)) = ((2 * Real.pi / ε : ℝ) : ℂ) := by
      have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      push_cast; field_simp
    rw [e1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have e2 : (-(-(x : ℂ)) ^ 2 / (4 * ((ε / 2 : ℝ) : ℂ))) = ((-x ^ 2 / (2 * ε) : ℝ) : ℂ) := by
      have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      push_cast; field_simp; ring
    rw [e2, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have h2 : ∫ p : Fin d → ℝ, cexp (-I * ((p ⬝ᵥ z : ℝ) : ℂ)) *
      cexp (-((ε / 2 : ℝ) : ℂ) * ((p ⬝ᵥ p : ℝ) : ℂ)) =
      ((Real.sqrt (2 * Real.pi / ε) ^ d * Real.exp (-(z ⬝ᵥ z) / (2 * ε)) : ℝ) : ℂ) := by
    have hfun : ∀ p : Fin d → ℝ, cexp (-I * ((p ⬝ᵥ z : ℝ) : ℂ)) *
        cexp (-((ε / 2 : ℝ) : ℂ) * ((p ⬝ᵥ p : ℝ) : ℂ)) =
        ∏ j, (cexp (I * (-(z j : ℂ)) * (p j : ℂ)) * cexp (-((ε / 2 : ℝ) : ℂ) * ((p j : ℝ) : ℂ) ^ 2)) := by
      intro p
      simp only [← Complex.exp_sum, ← Complex.exp_add, dotProduct]
      congr 1
      push_cast
      simp only [Finset.mul_sum, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring
    simp only [hfun]
    rw [integral_fintype_prod_volume_eq_prod (fun j (x : ℝ) ↦ cexp (I * (-(z j : ℂ)) * (x : ℂ)) *
      cexp (-((ε / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2))]
    simp only [h1]
    rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum]
    congr 3
    simp only [pow_two, dotProduct, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hint : Integrable (fun p : Fin d → ℝ ↦ cexp (-I * ((p ⬝ᵥ z : ℝ) : ℂ)) *
      cexp (-((ε / 2 : ℝ) : ℂ) * ((p ⬝ᵥ p : ℝ) : ℂ))) volume := by
    have hg := sospec_integrable_gauss (d := d) (half_pos hε)
    have hc : Continuous fun p : Fin d → ℝ ↦ cexp (-I * ((p ⬝ᵥ z : ℝ) : ℂ)) *
        cexp (-((ε / 2 : ℝ) : ℂ) * ((p ⬝ᵥ p : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.dotProduct continuous_const)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.dotProduct continuous_id))))
    refine hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    have h1 : ‖cexp (-I * ((p ⬝ᵥ z : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have h2 : ‖cexp (-((ε / 2 : ℝ) : ℂ) * ((p ⬝ᵥ p : ℝ) : ℂ))‖ = Real.exp (-(ε / 2) * (p ⬝ᵥ p)) := by
      rw [Complex.norm_exp]; congr 1; simp
    rw [h1, h2, one_mul]
  have h3 := congrArg Complex.re h2
  have h4 := integral_re hint
  simp only [RCLike.re_to_complex] at h4
  rw [← h4] at h3
  have h5 : ∀ p : Fin d → ℝ, (cexp (-I * ((p ⬝ᵥ z : ℝ) : ℂ)) *
      cexp (-((ε / 2 : ℝ) : ℂ) * ((p ⬝ᵥ p : ℝ) : ℂ))).re =
      Real.cos (p ⬝ᵥ z) * Real.exp (-(ε / 2) * (p ⬝ᵥ p)) := by
    intro p
    have : cexp (-I * ((p ⬝ᵥ z : ℝ) : ℂ)) * cexp (-((ε / 2 : ℝ) : ℂ) * ((p ⬝ᵥ p : ℝ) : ℂ)) =
        ((Real.cos (p ⬝ᵥ z) * Real.exp (-(ε / 2) * (p ⬝ᵥ p)) : ℝ) : ℂ) +
          ((-(Real.sin (p ⬝ᵥ z) * Real.exp (-(ε / 2) * (p ⬝ᵥ p))) : ℝ) : ℂ) * I := by
      rw [show -I * ((p ⬝ᵥ z : ℝ) : ℂ) = ((-(p ⬝ᵥ z) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, show -((ε / 2 : ℝ) : ℂ) * ((p ⬝ᵥ p : ℝ) : ℂ) =
          ((-(ε / 2) * (p ⬝ᵥ p) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [this]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  simp only [h5, Complex.ofReal_re] at h3
  simpa [neg_div] using h3


/-- The integral of the Fourier transform of the Gaussian is `(2π)^d`. -/
private theorem sospec_gauss_total {ε : ℝ} (hε : 0 < ε) :
    ∫ z : Fin d → ℝ, Real.sqrt (2 * Real.pi / ε) ^ d * Real.exp (-(z ⬝ᵥ z) / (2 * ε)) =
      (2 * Real.pi) ^ d := by
  have h : ∫ z : Fin d → ℝ, Real.exp (-(z ⬝ᵥ z) / (2 * ε)) = Real.sqrt (2 * Real.pi * ε) ^ d := by
    have hf : ∀ z : Fin d → ℝ, Real.exp (-(z ⬝ᵥ z) / (2 * ε)) =
        ∏ i, Real.exp (-(1 / (2 * ε)) * z i ^ 2) := by
      intro z
      rw [← Real.exp_sum]
      congr 1
      simp only [dotProduct, ← Finset.mul_sum, pow_two]
      ring
    simp only [hf]
    rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin d) (x : ℝ) ↦
      Real.exp (-(1 / (2 * ε)) * x ^ 2))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian]
    congr 2
    field_simp
  rw [integral_const_mul, h, ← mul_pow, ← Real.sqrt_mul (by positivity)]
  have : 2 * Real.pi / ε * (2 * Real.pi * ε) = (2 * Real.pi) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

/-- If the cosine transform of a continuous compactly supported `κ` is nonnegative, it is
integrable (`∫ ≤ (2π)^d sup |κ|`). -/
theorem sospec_integrable_fourier {κ : (Fin d → ℝ) → ℝ} (hκ : Continuous κ)
    (hs : HasCompactSupport κ) (h0 : ∀ p : Fin d → ℝ, 0 ≤ ∫ z, Real.cos (p ⬝ᵥ z) * κ z) :
    Integrable fun p : Fin d → ℝ ↦ ∫ z, Real.cos (p ⬝ᵥ z) * κ z := by
  set F : (Fin d → ℝ) → ℝ := fun p ↦ ∫ z, Real.cos (p ⬝ᵥ z) * κ z with hF
  have hκi : Integrable κ := hκ.integrable_of_hasCompactSupport hs
  have hcos : ∀ p z : Fin d → ℝ, ‖Real.cos (p ⬝ᵥ z) * κ z‖ ≤ ‖κ z‖ := fun p z ↦ by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hcm : Continuous fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ Real.cos (x.1 ⬝ᵥ x.2) * κ x.2 :=
    (Real.continuous_cos.comp (continuous_fst.dotProduct continuous_snd)).mul (hκ.comp continuous_snd)
  have hFc : Continuous F :=
    continuous_of_dominated (fun p ↦ (hcm.comp (Continuous.prodMk_right p)).aestronglyMeasurable)
      (fun p ↦ Filter.Eventually.of_forall (hcos p)) hκi.norm
      (Filter.Eventually.of_forall fun z ↦ hcm.comp (Continuous.prodMk_left z))
  obtain ⟨B, hB⟩ := hκ.bounded_above_of_compact_support hs
  have hbound : ∀ ε : ℝ, 0 < ε →
      Integrable (fun p ↦ F p * Real.exp (-(ε / 2) * (p ⬝ᵥ p))) ∧
        ∫ p, F p * Real.exp (-(ε / 2) * (p ⬝ᵥ p)) ≤ B * (2 * Real.pi) ^ d := by
    intro ε hε
    have hg := sospec_integrable_gauss (d := d) (half_pos hε)
    have hgc : Continuous fun p : Fin d → ℝ ↦ Real.exp (-(ε / 2) * (p ⬝ᵥ p)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.dotProduct continuous_id))
    have hprod : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
        Real.cos (x.1 ⬝ᵥ x.2) * κ x.2 * Real.exp (-(ε / 2) * (x.1 ⬝ᵥ x.1)))
        (volume.prod volume) := by
      refine (hg.mul_prod hκi.norm).mono' (hcm.mul (hgc.comp continuous_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_left (hcos _ _) (Real.exp_pos _).le
    have hFg : ∀ p, F p * Real.exp (-(ε / 2) * (p ⬝ᵥ p)) =
        ∫ z, Real.cos (p ⬝ᵥ z) * κ z * Real.exp (-(ε / 2) * (p ⬝ᵥ p)) :=
      fun p ↦ (integral_mul_const _ _).symm
    refine ⟨?_, ?_⟩
    · simp only [hFg]; exact hprod.integral_prod_left
    simp only [hFg]
    rw [integral_integral_swap hprod]
    have hin : ∀ z : Fin d → ℝ, ∫ p, Real.cos (p ⬝ᵥ z) * κ z * Real.exp (-(ε / 2) * (p ⬝ᵥ p)) =
        κ z * (Real.sqrt (2 * Real.pi / ε) ^ d * Real.exp (-(z ⬝ᵥ z) / (2 * ε))) := by
      intro z
      rw [← sospec_gauss_ft hε z, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      ring
    simp only [hin]
    rw [← sospec_gauss_total (d := d) hε, ← integral_const_mul]
    have hG : Integrable fun z : Fin d → ℝ ↦
        Real.sqrt (2 * Real.pi / ε) ^ d * Real.exp (-(z ⬝ᵥ z) / (2 * ε)) := by
      refine Integrable.const_mul ?_ _
      refine (sospec_integrable_gauss (d := d) (half_pos (inv_pos.2 hε))).congr
        (Filter.Eventually.of_forall fun z ↦ ?_)
      change Real.exp _ = Real.exp _
      congr 1
      field_simp
    refine integral_mono (hG.bdd_mul (c := B) hκ.aestronglyMeasurable (Filter.Eventually.of_forall hB))
      (hG.const_mul B) fun z ↦ ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB z)) (by positivity)
  refine ⟨hFc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
  have hlim : ∀ p : Fin d → ℝ, ENNReal.ofReal (F p) = Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal (F p * Real.exp (-((1 / (n + 1)) / 2) * (p ⬝ᵥ p)))) Filter.atTop := by
    intro p
    refine (Filter.Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).symm
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Continuous fun t : ℝ ↦ F p * Real.exp (-(t / 2) * (p ⬝ᵥ p)) := by fun_prop
    have h3 : F p * Real.exp (-(0 / 2) * (p ⬝ᵥ p)) = F p := by simp
    have h4 := (h2.tendsto 0).comp h1
    rw [h3] at h4
    exact h4
  have hm : ∀ n : ℕ, Measurable fun p : Fin d → ℝ ↦
      ENNReal.ofReal (F p * Real.exp (-((1 / (n + 1)) / 2) * (p ⬝ᵥ p))) := fun n ↦
    ENNReal.measurable_ofReal.comp (hFc.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.dotProduct continuous_id)))).measurable
  calc ∫⁻ p, ENNReal.ofReal (F p)
      = ∫⁻ p, Filter.liminf (fun n : ℕ ↦
          ENNReal.ofReal (F p * Real.exp (-((1 / (n + 1)) / 2) * (p ⬝ᵥ p)))) Filter.atTop :=
        lintegral_congr hlim
    _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ p,
          ENNReal.ofReal (F p * Real.exp (-((1 / (n + 1)) / 2) * (p ⬝ᵥ p)))) Filter.atTop :=
        lintegral_liminf_le hm
    _ ≤ ENNReal.ofReal (B * (2 * Real.pi) ^ d) := by
        refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
        have h := hbound (1 / (n + 1)) (by positivity)
        rw [← ofReal_integral_eq_lintegral_ofReal h.1
          (Filter.Eventually.of_forall fun p ↦ mul_nonneg (h0 p) (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal h.2
    _ < ⊤ := ENNReal.ofReal_lt_top

end IntermittentField
