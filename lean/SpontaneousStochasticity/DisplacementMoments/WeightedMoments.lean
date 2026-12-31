module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Disorder moments of errors times the confinement radius -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open MeasureTheory
open scoped ENNReal

/-- Hölder and Minkowski for the coefficient error plus a deterministic error
at a random radius. Only the two factors on the right need to be measurable. -/
theorem confinement_weighted_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F E W : Ω → ℝ}
    (hE : Measurable E) (hW : Measurable W) {a B C D p : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hE0 : ∀ j, 0 ≤ E j) (hF : ∀ᵐ j ∂μ, F j ≤ B * (E j + a) * W j)
    (hEmom : (∫⁻ j, ENNReal.ofReal (E j) ^ (2 * p) ∂μ) ^ (2 * p)⁻¹ ≤ ENNReal.ofReal C)
    (hWmom : (∫⁻ j, ENNReal.ofReal (W j) ^ (2 * p) ∂μ) ^ (2 * p)⁻¹ ≤ ENNReal.ofReal D) :
    (∫⁻ j, ENNReal.ofReal (F j) ^ p ∂μ) ^ p⁻¹ ≤ ENNReal.ofReal (B * (C + a) * D) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp2 : 0 < 2 * p := by positivity
  let e := fun j => ENNReal.ofReal (E j)
  let w := fun j => ENNReal.ofReal (W j)
  let b := fun _ : Ω => ENNReal.ofReal a
  have he : Measurable e := ENNReal.measurable_ofReal.comp hE
  have hw : Measurable w := ENNReal.measurable_ofReal.comp hW
  have hb : Measurable b := measurable_const
  have hM := ENNReal.lintegral_Lp_add_le (μ := μ) he.aemeasurable hb.aemeasurable (show 1 ≤ 2 * p by linarith)
  have hc : (∫⁻ j, b j ^ (2 * p) ∂μ) ^ (1 / (2 * p)) = ENNReal.ofReal a := by
    rw [show (fun j => b j ^ (2 * p)) = fun _ => ENNReal.ofReal a ^ (2 * p) from rfl,
      lintegral_const, measure_univ, mul_one, one_div, ENNReal.rpow_rpow_inv hp2.ne']
  have hM' : (∫⁻ j, (e + b) j ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ ENNReal.ofReal (C + a) := by
    rw [hc] at hM
    rw [ENNReal.ofReal_add hC ha]
    exact hM.trans (add_le_add_left (by simpa only [one_div] using hEmom) _)
  have hhold := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp0
    (show p < 2 * p by linarith) (show 1 / p = 1 / (2 * p) + 1 / (2 * p) by field_simp [hp0.ne']; ring)
    μ (he.add hb).aemeasurable hw.aemeasurable
  have hprod : (∫⁻ j, ((e + b) * w) j ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (C + a) * ENNReal.ofReal D :=
    hhold.trans (mul_le_mul' hM' (by simpa only [one_div] using hWmom))
  calc
    _ ≤ (∫⁻ j, (ENNReal.ofReal B * ((e + b) * w) j) ^ p ∂μ) ^ p⁻¹ := by
      apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp0.le)
      apply lintegral_mono_ae
      filter_upwards [hF] with j hj
      apply ENNReal.rpow_le_rpow _ hp0.le
      refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
      rw [mul_assoc, ENNReal.ofReal_mul hB, ENNReal.ofReal_mul (add_nonneg (hE0 j) ha),
        ENNReal.ofReal_add (hE0 j) ha]
      rfl
    _ = ENNReal.ofReal B * (∫⁻ j, ((e + b) * w) j ^ p ∂μ) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_const_mul _ (((he.add hb).mul hw).pow_const _),
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le), ENNReal.rpow_rpow_inv hp0.ne',
        one_div]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg hB (add_nonneg hC ha)), ENNReal.ofReal_mul hB, mul_assoc]
      exact mul_le_mul_right hprod _

/-- Reading a radius moment of order four times the test order as the
order-two-times moment of the squared radius. -/
theorem confinement_square_radius_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {r : Ω → ℝ} (hr : ∀ j, 0 ≤ r j) {p D : ℝ} (hp : 0 < p) (hD : 0 ≤ D)
    (h : (∫⁻ j, ENNReal.ofReal (r j) ^ (4 * p) ∂μ) ≤ ENNReal.ofReal D ^ (4 * p)) :
    (∫⁻ j, ENNReal.ofReal (r j ^ (2 : ℕ)) ^ (2 * p) ∂μ) ^ (2 * p)⁻¹ ≤
      ENNReal.ofReal (D ^ (2 : ℕ)) := by
  apply (ENNReal.rpow_inv_le_iff (by positivity : 0 < 2 * p)).mpr
  have hs (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (x ^ (2 : ℕ)) ^ (2 * p) =
      ENNReal.ofReal x ^ (4 * p) := by
    rw [ENNReal.ofReal_pow hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    push_cast
    ring_nf
  simpa only [hs _ (hr _), hs _ hD] using h

end SpontaneousStochasticity.DisplacementMoments
