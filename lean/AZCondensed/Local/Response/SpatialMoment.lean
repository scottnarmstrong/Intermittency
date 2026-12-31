module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Moments of a field fluctuating about its average on a smaller region

The spatial estimates use probability measures on the two regions. The difference
with the mean on the smaller region is controlled by the two-point increments.
Adapted from `AnomalousScaling/TwoLevel/B12/SpatialMoments.lean`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem lintegral_enorm_pow_le_of_eLpNorm'_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f : S → E} {r : ℝ} (hr : 0 < r) {B : ℝ≥0∞}
    (h : eLpNorm' f r μ ≤ B) :
    (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ≤ B ^ r := by
  rwa [eLpNorm'_eq_lintegral_enorm, one_div, ENNReal.rpow_inv_le_iff hr] at h

omit [CompleteSpace E] in
private theorem enorm_integral_rpow_le {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → E} (hf : AEStronglyMeasurable f ν) {r : ℝ} (hr : 1 ≤ r) :
    ‖∫ x, f x ∂ν‖ₑ ^ r ≤ ∫⁻ x, ‖f x‖ₑ ^ r ∂ν := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (f := f) (by norm_num : (0 : ℝ) < 1)
    hr hf
  simp only [measure_univ, ENNReal.one_rpow, mul_one, eLpNorm'_eq_lintegral_enorm,
    ENNReal.rpow_one, div_one] at h
  have hp := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans h) hr0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hp

/-- The random norm of a spatial fluctuation is bounded by the uniform moment of
the two-point increments. The two spatial probability measures may differ. -/
private theorem moment_spatial_fluctuation_le {μ : Measure Ω} [SFinite μ]
    {ν ρ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {F : Ω × X → E} (hF : StronglyMeasurable F)
    (hi : ∀ ω, Integrable (fun y ↦ F (ω, y)) ρ)
    {r : ℝ} (hr : 2 ≤ r) {B : ℝ≥0∞}
    (hB : ∀ᵐ x ∂ν, ∀ᵐ y ∂ρ, eLpNorm' (fun ω ↦ F (ω, x) - F (ω, y)) r μ ≤ B) :
    (∫⁻ ω, (eLpNorm' (fun x ↦ F (ω, x) - ∫ y, F (ω, y) ∂ρ) 2 ν) ^ r ∂μ) ^ (1 / r) ≤ B := by
  have hr0 : 0 < r := by linarith
  let G (ω : Ω) (x y : X) := F (ω, x) - F (ω, y)
  let A (ω : Ω) := ∫ y, F (ω, y) ∂ρ
  have hm₁ (x : X) :
      Measurable (fun p : Ω × X ↦ ‖G p.1 x p.2‖ₑ ^ r) := by
    refine Measurable.pow_const (StronglyMeasurable.enorm ?_) _
    exact (hF.comp_measurable (measurable_fst.prodMk measurable_const)).sub hF
  have hm₃ : Measurable (fun p : Ω × X ↦ ∫⁻ y, ‖G p.1 p.2 y‖ₑ ^ r ∂ρ) := by
    have hm : Measurable (fun p : (Ω × X) × X ↦ ‖G p.1.1 p.1.2 p.2‖ₑ ^ r) := by
      refine Measurable.pow_const (StronglyMeasurable.enorm ?_) _
      exact (hF.comp_measurable measurable_fst).sub
        (hF.comp_measurable (measurable_fst.fst.prodMk measurable_snd))
    exact hm.lintegral_prod_right'
  have hsec (ω : Ω) :
      (eLpNorm' (fun x ↦ F (ω, x) - A ω) 2 ν) ^ r ≤
        ∫⁻ x, ∫⁻ y, ‖G ω x y‖ₑ ^ r ∂ρ ∂ν := by
    have hmeas : AEStronglyMeasurable (fun x ↦ F (ω, x) - A ω) ν :=
      ((hF.comp_measurable measurable_prodMk_left).sub stronglyMeasurable_const).aestronglyMeasurable
    have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (by norm_num : (0 : ℝ) < 2) hr hmeas
    rw [measure_univ, ENNReal.one_rpow, mul_one] at h
    refine (ENNReal.rpow_le_rpow h hr0.le).trans ?_
    rw [eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    apply lintegral_mono
    intro x
    have he : (∫ y, G ω x y ∂ρ) = F (ω, x) - A ω := by
      simp only [G, A, integral_sub (integrable_const _) (hi ω), integral_const,
        probReal_univ, one_smul]
    change ‖F (ω, x) - A ω‖ₑ ^ r ≤ ∫⁻ y, ‖G ω x y‖ₑ ^ r ∂ρ
    rw [← he]
    exact enorm_integral_rpow_le
      (stronglyMeasurable_const.sub (hF.comp_measurable measurable_prodMk_left)).aestronglyMeasurable (by linarith)
  rw [one_div, ENNReal.rpow_inv_le_iff hr0]
  calc
    _ ≤ ∫⁻ ω, ∫⁻ x, ∫⁻ y, ‖G ω x y‖ₑ ^ r ∂ρ ∂ν ∂μ := lintegral_mono hsec
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ ω, ‖G ω x y‖ₑ ^ r ∂μ ∂ρ ∂ν := by
      rw [lintegral_lintegral_swap hm₃.aemeasurable]
      exact lintegral_congr fun x ↦ lintegral_lintegral_swap (hm₁ x).aemeasurable
    _ ≤ ∫⁻ _ : X, ∫⁻ _ : X, B ^ r ∂ρ ∂ν :=
      lintegral_mono_ae (hB.mono fun _ hx ↦ lintegral_mono_ae
        (hx.mono fun _ hy ↦ lintegral_enorm_pow_le_of_eLpNorm'_le hr0 hy))
    _ = B ^ r := by simp

/-- Minkowski's fluctuation estimate also bounds moments of order below two,
using the moment at order two in the increment estimate. -/
theorem eLpNorm_spatial_fluctuation_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν ρ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {F : Ω × X → E} (hF : StronglyMeasurable F)
    (hi : ∀ ω, Integrable (fun y ↦ F (ω, y)) ρ)
    {q r : ℝ} (_hq : 0 < q) (hqr : q ≤ r) (hr : 2 ≤ r) {B : ℝ≥0∞}
    (hB : ∀ᵐ x ∂ν, ∀ᵐ y ∂ρ, eLpNorm' (fun ω ↦ F (ω, x) - F (ω, y)) r μ ≤ B) :
    eLpNorm (fun ω ↦ (eLpNorm' (fun x ↦ F (ω, x) - ∫ y, F (ω, y) ∂ρ) 2 ν).toReal)
      (ENNReal.ofReal q) μ ≤ B := by
  let A (ω : Ω) := ∫ y, F (ω, y) ∂ρ
  let K (ω : Ω) := eLpNorm' (fun x ↦ F (ω, x) - A ω) 2 ν
  have hm : StronglyMeasurable (fun ω ↦ K ω) := by
    have hh := (hF.sub ((hF.integral_prod_right' (ν := ρ)).comp_measurable measurable_fst)).enorm.pow_const (2 : ℝ)
    exact (hh.lintegral_prod_right'.pow_const (1 / 2 : ℝ)).stronglyMeasurable
  have hs : AEStronglyMeasurable (fun ω ↦ (K ω).toReal) μ := hm.measurable.ennreal_toReal.aestronglyMeasurable
  have hr0 : 0 < r := by linarith
  calc
    _ ≤ eLpNorm (fun ω ↦ (K ω).toReal) (ENNReal.ofReal r) μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqr)
    _ ≤ B := by
      rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hs, ENNReal.toReal_ofReal hr0.le,
        eLpNorm'_eq_lintegral_enorm]
      refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by positivity))
        (moment_spatial_fluctuation_le hF hi hr hB)
      dsimp only
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hr0.le

end AZCondensed.Local.Response
