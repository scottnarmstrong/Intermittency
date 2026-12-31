module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
import AnomalousScaling.SecondOrder.Slopes.Conditional
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Relative moments of the lagged update

The weight is the observable of the lower shells. The conditional moments are
taken before averaging against that weight, as in *The multifractal structure*, §6.1, Step 1.
-/

public section

open MeasureTheory AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.Step

open AnomalousScaling.SecondOrder AnomalousScaling.Weighted

variable {Ω : Type*} {mΩ G : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
  [IsProbabilityMeasure μ]

private theorem step_cond_power_le (hG : G ≤ mΩ) {X W : Ω → ℝ≥0∞}
    {v t : ℝ} (hv : 0 ≤ v) (hvt : v ≤ t)
    (hX : AEMeasurable X μ) (hW : @foCondNorm Ω mΩ G μ t X ≤ᵐ[μ] W) :
    μ⁻[fun ω ↦ X ω ^ v | G] ≤ᵐ[μ] fun ω ↦ W ω ^ v := by
  rcases hv.eq_or_lt with rfl | hv'
  · simp only [ENNReal.rpow_zero, condLExp_const hG]
    exact Filter.EventuallyLE.rfl
  filter_upwards [so_condNorm_mono_exponent hG hv' hvt hX, hW] with ω h₁ h₂
  have hh := ENNReal.rpow_le_rpow (h₁.trans h₂) hv'.le
  change (μ⁻[fun ω ↦ X ω ^ v | G] ω ^ (1 / v)) ^ v ≤ _ at hh
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hv'.ne', ENNReal.rpow_one] at hh

/-- A conditional multiplier bound at order four and a weighted moment of its
envelope control every multiplier power up to twice the pressure order. -/
theorem step_relative_multiplier_moment_of_conditional_bounds (hG : G ≤ mΩ)
    {p v : ℝ} (hp₂ : p ≤ 2) (hv : 0 < v) (hvp : v ≤ 2 * p)
    {W Z σ : Ω → ℝ≥0∞} (hW : Measurable[G] W) (hσ : AEMeasurable σ μ)
    (hZm : AEMeasurable Z μ)
    (hZ₁ : ∀ᵐ ω ∂μ, 1 ≤ Z ω) {A D : ℝ≥0∞}
    (hσC : @foCondNorm Ω mΩ G μ 4 σ ≤ᵐ[μ] fun ω ↦ A * Z ω)
    (hZ : ∫⁻ ω, W ω * Z ω ^ (2 * p) ∂μ ≤ D) :
    ∫⁻ ω, W ω * σ ω ^ v ∂μ ≤ A ^ v * D := by
  have hσv := step_cond_power_le hG hv.le
    (show v ≤ 4 by linarith only [hvp, hp₂]) hσ hσC
  rw [← so_lintegral_mul_condLExp hG hW (hσ.pow_const v)]
  calc
    _ ≤ ∫⁻ ω, A ^ v * (W ω * Z ω ^ (2 * p)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hσv, hZ₁] with ω hω hZω
      calc
        _ ≤ W ω * (A * Z ω) ^ v := by gcongr
        _ = A ^ v * (W ω * Z ω ^ v) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hv.le, mul_left_comm]
        _ ≤ _ := by gcongr
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ (f := fun ω ↦ W ω * Z ω ^ (2 * p))
        ((hW.mono hG le_rfl).aemeasurable.mul (hZm.pow_const _))]
      gcongr

omit [IsProbabilityMeasure μ] in
private theorem step_weighted_cauchy_schwarz {W X Y : Ω → ℝ≥0∞}
    (hW : AEMeasurable W μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    ∫⁻ ω, W ω * (X ω * Y ω) ∂μ ≤
      (∫⁻ ω, W ω * X ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, W ω * Y ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  let ν := μ.withDensity W
  have hν := withDensity_absolutelyContinuous μ W
  have h (f : Ω → ℝ≥0∞) (hf : AEMeasurable f μ) :
      ∫⁻ ω, W ω * f ω ∂μ = ∫⁻ ω, f ω ∂ν := by
    simpa only [ν, Pi.mul_apply] using (lintegral_withDensity_eq_lintegral_mul₀ hW hf).symm
  rw [h (fun ω ↦ X ω * Y ω) (hX.mul hY), h _ (hX.pow_const (2 : ℝ)),
    h _ (hY.pow_const (2 : ℝ))]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two (hX.mono_ac hν)
    (hY.mono_ac hν)

private theorem step_cond_weighted_product (hG : G ≤ mΩ)
    {p k : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hkp : k ≤ p)
    {σ T Y Z : Ω → ℝ≥0∞} (hσ : AEMeasurable σ μ) (hT : AEMeasurable T μ)
    (hY : AEMeasurable Y μ) {A B : ℝ≥0∞}
    (hσC : @foCondNorm Ω mΩ G μ (4 * p) σ ≤ᵐ[μ] fun ω ↦ A * Z ω)
    (hTC : @foCondNorm Ω mΩ G μ (4 * p) T ≤ᵐ[μ] fun _ ↦ B) :
    μ⁻[fun ω ↦ (σ ω ^ k * T ω ^ p) * Y ω ^ p | G] ≤ᵐ[μ]
      fun ω ↦ (A ^ k * B ^ p) * (Z ω ^ k * μ⁻[fun x ↦ Y x ^ (2 * p) | G] ω ^ (1 / 2 : ℝ)) := by
  have hσ₄ := step_cond_power_le hG (show 0 ≤ 4 * k by positivity)
    (show 4 * k ≤ 4 * p by gcongr) hσ hσC
  have hT₄ := step_cond_power_le hG (show 0 ≤ 4 * p by positivity) le_rfl hT hTC
  let U (ω : Ω) := σ ω ^ k * T ω ^ p
  have hU : AEMeasurable U μ := (hσ.pow_const k).mul (hT.pow_const p)
  have hc₂ := wtCondLExp_holder hG hU (hY.pow_const p) Real.HolderConjugate.two_two
  have hpow (X : Ω → ℝ≥0∞) (s : ℝ) :
      (fun ω ↦ (X ω ^ s) ^ (2 : ℝ)) = fun ω ↦ X ω ^ (2 * s) := by
    funext ω
    rw [← ENNReal.rpow_mul, mul_comm]
  have hprod :
      (fun ω ↦ U ω ^ (2 : ℝ)) = fun ω ↦ σ ω ^ (2 * k) * T ω ^ (2 * p) := by
    funext ω
    dsimp only [U]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_comm k, mul_comm p]
  have hc₁ := wtCondLExp_holder hG (hσ.pow_const (2 * k)) (hT.pow_const (2 * p))
    Real.HolderConjugate.two_two
  simp only [hpow, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at hc₁
  simp only [hprod, hpow] at hc₂
  filter_upwards [hc₁, hc₂, hσ₄, hT₄] with ω hc₁ hc₂ hσ₄ hT₄
  have hh := hc₁.trans (show _ ≤ ((A * Z ω) ^ (4 * k)) ^ (1 / 2 : ℝ) *
    (B ^ (4 * p)) ^ (1 / 2 : ℝ) by gcongr)
  calc
    _ ≤ _ := hc₂
    _ ≤ ((((A * Z ω) ^ (4 * k)) ^ (1 / 2 : ℝ)) * (B ^ (4 * p)) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        μ⁻[fun x ↦ Y x ^ (2 * p) | G] ω ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      simp only [← ENNReal.rpow_mul, show ∀ u : ℝ, 4 * u * (1 / 2) * (1 / 2) = u by intro; ring,
        ENNReal.mul_rpow_of_nonneg _ _ hk]
      ac_rfl

/-- A relative pointwise two-level error, a fresh-factor bound and conditional
slope control give the weighted remainder rates. The zero multiplier power
uses the conditional moment of the constant one. -/
theorem step_relative_remainder_moment_of_conditional_bounds (hG : G ≤ mΩ)
    {p k : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hkp : k ≤ p)
    {r W Z σ T Y : Ω → ℝ≥0∞} (hW : Measurable[G] W)
    (hσ : AEMeasurable σ μ) (hT : AEMeasurable T μ) (hY : AEMeasurable Y μ)
    (hZ : AEMeasurable Z μ) (hZ₁ : ∀ᵐ ω ∂μ, 1 ≤ Z ω)
    (hr : ∀ᵐ ω ∂μ, r ω ^ p ≤ W ω * (T ω ^ p * Y ω ^ p))
    {A B D₁ D₂ : ℝ≥0∞} (hσC : @foCondNorm Ω mΩ G μ (4 * p) σ ≤ᵐ[μ] fun ω ↦ A * Z ω)
    (hTC : @foCondNorm Ω mΩ G μ (4 * p) T ≤ᵐ[μ] fun _ ↦ B)
    (hZD : ∫⁻ ω, W ω * Z ω ^ (2 * p) ∂μ ≤ D₁)
    (hYD : ∫⁻ ω, W ω * Y ω ^ (2 * p) ∂μ ≤ D₂) :
    ∫⁻ ω, r ω ^ p * σ ω ^ k ∂μ ≤ (A ^ k * B ^ p) *
      (D₁ ^ (1 / 2 : ℝ) * D₂ ^ (1 / 2 : ℝ)) := by
  let Y₂ := μ⁻[fun ω ↦ Y ω ^ (2 * p) | G]
  have hWM : AEMeasurable W μ := (hW.mono hG le_rfl).aemeasurable
  have hY₂ : Measurable[mΩ] Y₂ := (measurable_condLExp G μ _).mono hG le_rfl
  let U (ω : Ω) := (σ ω ^ k * T ω ^ p) * Y ω ^ p
  have hU : AEMeasurable U μ := ((hσ.pow_const k).mul (hT.pow_const p)).mul (hY.pow_const p)
  have hcond := step_cond_weighted_product hG hp hk hkp hσ hT hY hσC hTC
  calc
    _ ≤ ∫⁻ ω, W ω * U ω ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hr] with ω hω
      calc
        _ ≤ (W ω * (T ω ^ p * Y ω ^ p)) * σ ω ^ k := by gcongr
        _ = _ := by dsimp only [U]; ac_rfl
    _ = ∫⁻ ω, W ω * μ⁻[U | G] ω ∂μ := (so_lintegral_mul_condLExp hG hW hU).symm
    _ ≤ ∫⁻ ω, (A ^ k * B ^ p) * (W ω * (Z ω ^ k * Y₂ ω ^ (1 / 2 : ℝ))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hcond] with ω hω
      calc
        _ ≤ W ω * ((A ^ k * B ^ p) * (Z ω ^ k * Y₂ ω ^ (1 / 2 : ℝ))) := by gcongr
        _ = _ := by ac_rfl
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ (f := fun ω ↦ W ω * (Z ω ^ k * Y₂ ω ^ (1 / 2 : ℝ)))
        (hWM.mul ((hZ.pow_const _).mul (hY₂.aemeasurable.pow_const _)))]
      gcongr
      refine (step_weighted_cauchy_schwarz hWM (hZ.pow_const k)
        (hY₂.aemeasurable.pow_const _)).trans ?_
      simp only [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
      rw [so_lintegral_mul_condLExp hG hW (hY.pow_const (2 * p))]
      gcongr
      refine (lintegral_mono_ae ?_).trans hZD
      filter_upwards [hZ₁] with ω hω
      rw [mul_comm k]
      gcongr

end AnomalousScaling.Step
