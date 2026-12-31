module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Weighted moments in the local comparison

The weighted probability measure gives monotonicity of moments, and
Cauchy–Schwarz bounds the higher weighted moment by an ordinary moment.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace AZCondensed.LocalStability

/-- Equation (7.24). For a normalized nonnegative weight with second moment bounded by (C_ζ^t), the
weighted moment at order (aq) is bounded by the weighted moment at order (at), then by
Cauchy–Schwarz and the ordinary moment at order (2at). The moments are extended nonnegative
integrals. -/
theorem exists_weighted_moment_le (Cζ : ℝ≥0) (hCζ : 1 ≤ Cζ) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {ζ Y : Ω → ℝ≥0∞}
      (_ : AEMeasurable ζ μ) (_ : AEMeasurable Y μ)
      {q t a : ℝ}, 1 ≤ q → q ≤ t → 1 ≤ a →
      (∫⁻ ω, ζ ω ∂μ) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂μ) ≤ (Cζ : ℝ≥0∞) ^ t →
      (∫⁻ ω, ζ ω * Y ω ^ (a * q) ∂μ) ^ (1 / (a * q)) ≤
        (∫⁻ ω, ζ ω * Y ω ^ (a * t) ∂μ) ^ (1 / (a * t)) ∧
      (∫⁻ ω, ζ ω * Y ω ^ (a * t) ∂μ) ^ (1 / (a * t)) ≤
        (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 * a * t)) *
        (∫⁻ ω, Y ω ^ (2 * a * t) ∂μ) ^ (1 / (2 * a * t)) ∧
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 * a * t)) *
        (∫⁻ ω, Y ω ^ (2 * a * t) ∂μ) ^ (1 / (2 * a * t)) ≤
        (C : ℝ≥0∞) * (∫⁻ ω, Y ω ^ (2 * a * t) ∂μ) ^ (1 / (2 * a * t)) := by
  refine ⟨Cζ, ?_⟩
  intro Ω _ μ _ ζ Y hζ hY q t a hq hqt ha hmass hmoment
  have ht : 1 ≤ t := hq.trans hqt
  have hqpos : 0 < a * q := by positivity
  have htpos : 0 < a * t := by positivity
  let ν := μ.withDensity ζ
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass]⟩
  have hweighted (r : ℝ) :
      ∫⁻ ω, ζ ω * Y ω ^ r ∂μ = ∫⁻ ω, Y ω ^ r ∂ν := by
    simpa only [ν, Pi.mul_apply] using
      (lintegral_withDensity_eq_lintegral_mul₀ hζ (hY.pow_const r)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hweighted (a * q), hweighted (a * t)]
    have h := eLpNorm'_le_eLpNorm'_of_exponent_le hqpos
      (mul_le_mul_of_nonneg_left hqt (by positivity)) ν
      (hY.mono_ac (withDensity_absolutelyContinuous μ ζ)).aestronglyMeasurable
    simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using h
  · have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
      Real.HolderConjugate.two_two hζ (hY.pow_const (a * t))
    simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at hCS
    rw [show a * t * 2 = 2 * a * t by ring] at hCS
    have h := ENNReal.rpow_le_rpow hCS (show 0 ≤ 1 / (a * t) by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show 1 / 2 * (1 / (a * t)) = 1 / (2 * a * t) by
        ring] at h
    exact h
  · refine mul_le_mul' ?_ le_rfl
    calc
      _ ≤ ((Cζ : ℝ≥0∞) ^ t) ^ (1 / (2 * a * t)) :=
        ENNReal.rpow_le_rpow hmoment (by positivity)
      _ = (Cζ : ℝ≥0∞) ^ (1 / (2 * a)) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
      _ ≤ (Cζ : ℝ≥0∞) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hCζ)
          (by apply (div_le_iff₀ (by positivity)).2; linarith)
      _ = _ := ENNReal.rpow_one _

end AZCondensed.LocalStability
