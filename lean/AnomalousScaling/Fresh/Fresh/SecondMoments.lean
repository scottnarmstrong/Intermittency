module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Fresh.Cov.Moments

/-!
# Second-moment bounds used for shell covariances

Both sub-Gaussian and nonnegative integral bounds give (L^2) estimates.
The difference of two cross moments is controlled by Cauchy–Schwarz.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

/-- Conversion of a sub-Gaussian estimate to a finite second moment. -/
theorem memLp_two_and_integral_sq_le_of_psi2Norm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hψ : psi2Norm f μ ≤ ENNReal.ofReal B) :
    MemLp f 2 μ ∧ ∫ ω, f ω ^ 2 ∂μ ≤ (3 * B) ^ 2 := by
  have h := Vector.integral_pow_le_of_psi2Norm hf.norm.aemeasurable (fun _ ↦ norm_nonneg _)
    hB ((psi2Norm_norm f).le.trans hψ) two_ne_zero
  have hsq : ∀ ω, ‖f ω‖ ^ 2 = f ω ^ 2 := fun ω ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp only [hsq, Nat.cast_ofNat] at h
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h.1, h.2.trans ?_⟩
  apply pow_le_pow_left₀ (by positivity) _ 2
  have hroot : Real.sqrt 2 ≤ 3 / 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith only [mul_le_mul_of_nonneg_right hroot hB]

/-- A nonnegative integral estimate gives the corresponding finite second moment. -/
theorem memLp_two_and_integral_sq_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ ENNReal.ofReal (B ^ 2)) :
    MemLp f 2 μ ∧ ∫ ω, f ω ^ 2 ∂μ ≤ B ^ 2 := by
  refine ⟨memLp_two_of_lintegral_sq_le hf h, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) (hf.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) h

private theorem abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAf : (∫ ω, f ω ^ 2 ∂μ) ≤ A ^ 2) (hBg : (∫ ω, g ω ^ 2 ∂μ) ≤ B ^ 2) :
    |∫ ω, f ω * g ω ∂μ| ≤ A * B := by
  have hs {u : Ω → ℝ} (hu : MemLp u 2 μ) : Integrable (fun ω ↦ |u ω| ^ 2) μ := by
    simpa only [sq_abs] using (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  have hfm : AEMeasurable (fun ω ↦ |f ω|) μ := by
    simpa only [Real.norm_eq_abs] using hf.aemeasurable.norm
  have hgm : AEMeasurable (fun ω ↦ |g ω|) μ := by
    simpa only [Real.norm_eq_abs] using hg.aemeasurable.norm
  have h := Vector.integrable_mul_and_integral_mul_le hfm hgm
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (hs hf) (hs hg) hA hB
    (by simpa only [sq_abs] using hAf) (by simpa only [sq_abs] using hBg)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul, Real.norm_eq_abs] using h.2)

/-- A cross-moment perturbation bound with (L^2) bounds on the two errors. -/
theorem abs_integral_mul_sub_le_of_secondMoments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g f' g' : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hf' : MemLp f' 2 μ) (hg' : MemLp g' 2 μ)
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hgB : (∫ ω, g ω ^ 2 ∂μ) ≤ B ^ 2) (hf'B : (∫ ω, f' ω ^ 2 ∂μ) ≤ B ^ 2)
    (hfE : (∫ ω, (f ω - f' ω) ^ 2 ∂μ) ≤ E ^ 2)
    (hgE : (∫ ω, (g ω - g' ω) ^ 2 ∂μ) ≤ E ^ 2) :
    |(∫ ω, f ω * g ω ∂μ) - (∫ ω, f' ω * g' ω ∂μ)| ≤ 2 * B * E := by
  have he : (∫ ω, f ω * g ω ∂μ) - (∫ ω, f' ω * g' ω ∂μ) =
      (∫ ω, (f ω - f' ω) * g ω ∂μ) + (∫ ω, f' ω * (g ω - g' ω) ∂μ) := by
    have h₁ : Integrable (fun ω ↦ (f ω - f' ω) * g ω) μ := (hf.sub hf').integrable_mul hg
    have h₂ : Integrable (fun ω ↦ f' ω * (g ω - g' ω)) μ := hf'.integrable_mul (hg.sub hg')
    have h₃ : Integrable (fun ω ↦ f ω * g ω) μ := hf.integrable_mul hg
    have h₄ : Integrable (fun ω ↦ f' ω * g' ω) μ := hf'.integrable_mul hg'
    rw [← integral_add h₁ h₂, ← integral_sub h₃ h₄]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [he]
  refine (abs_add_le ..).trans ?_
  exact (add_le_add (abs_integral_mul_le (hf.sub hf') hg hE hB hfE hgB)
    (abs_integral_mul_le hf' (hg.sub hg') hB hE hf'B hgE)).trans_eq (by ring)

end AnomalousScaling.Fresh
