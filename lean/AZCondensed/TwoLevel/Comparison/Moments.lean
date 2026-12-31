module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Finite sums in the tilted moments of the two-level argument -/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.TwoLevel

/-- Under a finite density, the moment of a variable dominated by a finite
sum is bounded by the sum of the moments of its measurable majorants. -/
theorem weightedMoment_le_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ζ X : Ω → ℝ≥0∞}
    (hζ : AEMeasurable ζ μ) (hζfin : ∀ᵐ ω ∂μ, ζ ω < ⊤)
    {q : ℝ} (hq : 1 ≤ q) (s : Finset ι) (Y : ι → Ω → ℝ≥0∞)
    (hY : ∀ i ∈ s, AEMeasurable (Y i) μ) (hX : ∀ ω, X ω ≤ ∑ i ∈ s, Y i ω) :
    (∫⁻ ω, ζ ω * X ω ^ q ∂μ) ^ (1 / q) ≤
      ∑ i ∈ s, (∫⁻ ω, ζ ω * Y i ω ^ q ∂μ) ^ (1 / q) := by
  let μ' := μ.withDensity ζ
  have he (f : Ω → ℝ≥0∞) :
      ∫⁻ ω, ζ ω * f ω ^ q ∂μ = ∫⁻ ω, f ω ^ q ∂μ' :=
    (lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hζ hζfin (fun ω ↦ f ω ^ q)).symm
  have hn (f : Ω → ℝ≥0∞) : (∫⁻ ω, f ω ^ q ∂μ') ^ (1 / q) = eLpNorm' f q μ' := by
    simp only [eLpNorm', enorm_eq_self]
  simp_rw [he, hn]
  refine le_trans ?_ (eLpNorm'_sum_le (μ := μ') (q := q)
    (fun i hi ↦ ((hY i hi).mono_ac (withDensity_absolutelyContinuous μ ζ)).aestronglyMeasurable) hq)
  rw [← hn, ← hn]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ (by linarith)) (by positivity)
  simpa only [Finset.sum_apply] using hX ω

/-- Constants factor out of the weighted moment at a positive finite order. -/
theorem weightedMoment_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ζ F : Ω → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤) {q : ℝ} (hq : 0 < q) :
    (∫⁻ ω, ζ ω * (C * F ω) ^ q ∂μ) ^ (1 / q) =
      C * (∫⁻ ω, ζ ω * F ω ^ q ∂μ) ^ (1 / q) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_left_comm (ζ _)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hC),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq.ne']

end AZCondensed.TwoLevel
