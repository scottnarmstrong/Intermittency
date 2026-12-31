module

public import AnomalousScaling.TwoLevel.B12.SpatialMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The spatial square-sum estimate

For the localization in AZ 09:520–525, the local integrals carry the
nonnegative deterministic dipole weights. Normalize each weight and
apply Minkowski in `L^{q/2}` to their squares.
-/

public section

open MeasureTheory
open scoped ENNReal Real

namespace AnomalousScaling.TwoLevel

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} [SFinite μ]

/-- The moment of a spatial integral is bounded by the mass of its nonnegative weight
times a uniform bound for the spatial sections. -/
theorem eLpNorm'_weightedSpatialIntegral_le {F : Ω × X → ℝ} (hF : Measurable F)
    {w : X → ℝ} (hw : Measurable w) (hi : Integrable w ν) (hw₀ : ∀ x, 0 ≤ w x)
    {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ᵐ x ∂ν, eLpNorm' (fun ω ↦ F (ω, x)) q μ ≤ B) :
    eLpNorm' (fun ω ↦ ∫ x, w x * F (ω, x) ∂ν) q μ ≤ ENNReal.ofReal (∫ x, w x ∂ν) * B := by
  let a := ∫ x, w x ∂ν
  have ha : 0 ≤ a := integral_nonneg hw₀
  rcases ha.eq_or_lt with hzero | hpos
  · have hwa : w =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hw₀ hi).1 hzero.symm
    have hz (ω : Ω) : ∫ x, w x * F (ω, x) ∂ν = 0 :=
      integral_eq_zero_of_ae (hwa.mono fun x hx ↦ by
        change w x * F (ω, x) = 0
        rw [show w x = 0 from hx, zero_mul])
    rw [show (fun ω ↦ ∫ x, w x * F (ω, x) ∂ν) = 0 from funext hz,
      eLpNorm'_zero (zero_lt_one.trans_le hq)]
    exact zero_le
  let ρ := ν.withDensity fun x ↦ ENNReal.ofReal (a⁻¹ * w x)
  have he (f : X → ℝ) : ∫ x, f x ∂ρ = a⁻¹ * ∫ x, w x * f x ∂ν := by
    rw [show ρ = _ from rfl, integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 ha) (hw₀ _)), smul_eq_mul,
        mul_assoc, integral_const_mul]
    · exact (hw.const_mul _).ennreal_ofReal
    · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hm : Measurable fun x ↦ ENNReal.ofReal (a⁻¹ * w x) := (hw.const_mul _).ennreal_ofReal
  have : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    rw [show ρ = _ from rfl, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul a⁻¹)
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.2 ha) (hw₀ x)),
      integral_const_mul, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  have h := eLpNorm'_spatialAverage_le (ν := ρ) hF.stronglyMeasurable hq
    ((withDensity_absolutelyContinuous ν _).ae_le hB)
  have hscale : (fun ω ↦ ∫ x, w x * F (ω, x) ∂ν) =
      a • (fun ω ↦ ∫ x, F (ω, x) ∂ρ) := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, he, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [hscale]
  refine (eLpNorm'_const_smul_le (c := a) (zero_lt_one.trans_le hq)).trans ?_
  rw [Real.enorm_of_nonneg ha]
  exact mul_le_mul_right h _

/-- The (L^q) norm of the spatial square sum is bounded by the square sum of the masses
times the uniform (L^q) norm. This is the Minkowski step in AZ 09:523–525. -/
theorem eLpNorm'_sqrt_sum_sq_weightedSpatialIntegral_le {ι : Type*} (s : Finset ι)
    {ν : ι → Measure X} [∀ i, SFinite (ν i)] {w : ι → X → ℝ}
    (hw : ∀ i ∈ s, Measurable (w i)) (hi : ∀ i ∈ s, Integrable (w i) (ν i))
    (hw₀ : ∀ i ∈ s, ∀ x, 0 ≤ w i x) {F : Ω × X → ℝ} (hF : Measurable F)
    {q : ℝ} (hq : 2 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ i ∈ s, ∀ᵐ x ∂ν i, eLpNorm' (fun ω ↦ F (ω, x)) q μ ≤ B) :
    eLpNorm' (fun ω ↦ √(∑ i ∈ s, (∫ x, w i x * F (ω, x) ∂ν i) ^ 2)) q μ ≤
      ENNReal.ofReal √(∑ i ∈ s, (∫ x, w i x ∂ν i) ^ 2) * B := by
  let A (i : ι) (ω : Ω) := ∫ x, w i x * F (ω, x) ∂ν i
  let a (i : ι) := ∫ x, w i x ∂ν i
  have ha i (his : i ∈ s) : 0 ≤ a i := integral_nonneg (hw₀ i his)
  have hA i (his : i ∈ s) : Measurable (A i) :=
    (((hw i his).comp measurable_snd).mul hF).stronglyMeasurable.integral_prod_right'.measurable
  let Y (ω : Ω) := ∑ i ∈ s, A i ω ^ 2
  have hY ω : 0 ≤ Y ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm (i : ι) : eLpNorm' (fun ω ↦ A i ω ^ 2) (q / 2) μ = eLpNorm' (A i) q μ ^ 2 := by
    have h := eLpNorm'_norm_rpow (μ := μ) (A i) (q / 2) 2 (by norm_num)
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, div_mul_cancel₀ q (two_ne_zero : (2 : ℝ) ≠ 0),
      ENNReal.rpow_two] using h
  have hs : eLpNorm' Y (q / 2) μ ≤ ENNReal.ofReal (∑ i ∈ s, a i ^ 2) * B ^ 2 := by
    calc
      _ ≤ ∑ i ∈ s, eLpNorm' (A i) q μ ^ 2 := by
        simp_rw [← hnorm]
        rw [show Y = ∑ i ∈ s, (fun ω ↦ A i ω ^ 2) from
          funext fun ω ↦ (Finset.sum_apply ω s (fun i ω ↦ A i ω ^ 2)).symm]
        exact eLpNorm'_sum_le (μ := μ) (q := q / 2)
          (fun i his ↦ ((hA i his).pow_const 2).aestronglyMeasurable) (by linarith)
      _ ≤ ∑ i ∈ s, ENNReal.ofReal (a i ^ 2) * B ^ 2 := by
        refine Finset.sum_le_sum fun i his ↦ ?_
        rw [ENNReal.ofReal_pow (ha i his), ← mul_pow]
        exact pow_le_pow_left' (eLpNorm'_weightedSpatialIntegral_le hF (hw i his)
          (hi i his) (hw₀ i his) (by linarith) (hB i his)) 2
      _ = _ := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  have he := eLpNorm'_norm_rpow (μ := μ) Y q (1 / 2) (by norm_num)
  simp only [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (hY _), mul_one_div] at he
  rw [he]
  refine (ENNReal.rpow_le_rpow hs (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num [a]

end AnomalousScaling.TwoLevel
