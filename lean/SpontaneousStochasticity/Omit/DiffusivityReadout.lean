module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Taking the mean in the omission flux equation -/

public section

namespace SpontaneousStochasticity.Omit

open MeasureTheory
open scoped ENNReal

private theorem omission_integral_norm_le_lpNorm_eight {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → E} (hF : MemLp F 8 μ) :
    (∫ ω, ‖F ω‖ ∂μ) ≤ lpNorm F 8 μ := by
  rw [← lpNorm_one_eq_integral_norm hF.aestronglyMeasurable]
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hF.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

/-- The expected normalized flux difference is bounded by the size of the
box gradient error and the two terms in its normalized load. This is the
expectation step in sections/05-contraction.tex:231. -/
theorem omission_expected_flux_difference_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z V H : Ω → E} {T : Ω → E →L[ℝ] E} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hV : MemLp V 8 μ) (hH : MemLp H 8 μ)
    (hZ : Integrable Z μ)
    (hT : ∀ᵐ ω ∂μ, ‖T ω‖ ≤ ρ)
    (he : ∀ᵐ ω ∂μ, Z ω = V ω + T ω (V ω) + H ω) :
    ‖∫ ω, Z ω ∂μ‖ ≤ (1 + ρ) * lpNorm V 8 μ + lpNorm H 8 μ := by
  have hp : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ (1 + ρ) * ‖V ω‖ + ‖H ω‖ := by
    filter_upwards [hT, he] with ω ht he
    rw [he, add_mul, one_mul]
    have hmul := ((T ω).le_opNorm (V ω)).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    have hadd : ‖V ω + T ω (V ω)‖ ≤ ‖V ω‖ + ρ * ‖V ω‖ :=
      (norm_add_le _ _).trans (add_le_add_right hmul _)
    exact (norm_add_le _ _).trans (add_le_add_left hadd _)
  have hVi : Integrable V μ := hV.integrable (by norm_num)
  have hHi : Integrable H μ := hH.integrable (by norm_num)
  calc
    _ ≤ ∫ ω, ‖Z ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (1 + ρ) * ‖V ω‖ + ‖H ω‖ ∂μ :=
      integral_mono_ae hZ.norm ((hVi.norm.const_mul _).add hHi.norm) hp
    _ = (1 + ρ) * (∫ ω, ‖V ω‖ ∂μ) + ∫ ω, ‖H ω‖ ∂μ := by
      rw [integral_add (hVi.norm.const_mul _) hHi.norm, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (omission_integral_norm_le_lpNorm_eight hV)
      (by linarith)) (omission_integral_norm_le_lpNorm_eight hH)

end SpontaneousStochasticity.Omit
