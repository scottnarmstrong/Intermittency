module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interpolation for the chain defect

The Hölder argument at AZ `sections/11-second-order.tex:209` with the same weight in both
moments. The measure can include a finite cell average.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Two weighted (p)-moments interpolate to a weighted mixed moment. The endpoint (q=p)
is an equality in Hölder's inequality. -/
theorem so_lintegral_mixed_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X A B : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hA : AEMeasurable A μ)
    (hB : AEMeasurable B μ) {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    (∫⁻ ω, X ω ^ p * A ω ^ (p - q) * B ω ^ q ∂μ) ≤
      (∫⁻ ω, X ω ^ p * A ω ^ p ∂μ) ^ ((p - q) / p) *
        (∫⁻ ω, X ω ^ p * B ω ^ p ∂μ) ^ (q / p) := by
  have hp := hq.trans_le hqp
  rcases hqp.lt_or_eq with hqp | rfl
  swap
  · simp [hp.ne']
  let a := (p - q) / p
  let b := q / p
  have ha : 0 < a := div_pos (sub_pos.2 hqp) hp
  have hb : 0 < b := div_pos hq hp
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, sub_add_cancel, div_self hp.ne']
  have hpa : p * a = p - q := by dsimp [a]; field_simp
  have hpb : p * b = q := by dsimp [b]; field_simp
  have hconj : a⁻¹.HolderConjugate b⁻¹ :=
    ⟨by simpa only [inv_inv, inv_one] using hab, inv_pos.2 ha, inv_pos.2 hb⟩
  let f := fun ω ↦ X ω ^ p * A ω ^ p
  let g := fun ω ↦ X ω ^ p * B ω ^ p
  have hf : AEMeasurable (fun ω ↦ f ω ^ a) μ := ((hX.pow_const p).mul (hA.pow_const p)).pow_const a
  have hg : AEMeasurable (fun ω ↦ g ω ^ b) μ := ((hX.pow_const p).mul (hB.pow_const p)).pow_const b
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf hg
  have hf' (ω : Ω) : (f ω ^ a) ^ a⁻¹ = f ω := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', ENNReal.rpow_one]
  have hg' (ω : Ω) : (g ω ^ b) ^ b⁻¹ = g ω := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hb.ne', ENNReal.rpow_one]
  have hm (ω : Ω) : f ω ^ a * g ω ^ b = X ω ^ p * A ω ^ (p - q) * B ω ^ q := by
    dsimp only [f, g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      hpa, hpb]
    calc
      _ = (X ω ^ (p - q) * X ω ^ q) * A ω ^ (p - q) * B ω ^ q := by ac_rfl
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hqp.le) hq.le, sub_add_cancel]
  simpa only [Pi.mul_apply, hm, hf', hg', one_div, inv_inv] using h

/-- The arithmetic in the last two sentences of Step 1, including the endpoint (q=p). -/
theorem so_mixed_bound_of_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X A B : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hA : AEMeasurable A μ)
    (hB : AEMeasurable B μ) {p q γ C : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hγ : 0 ≤ γ) (hrange : p ^ 2 * γ ≤ 1) (hC : 1 ≤ C) {S : ℝ≥0∞}
    (hη : (∫⁻ ω, X ω ^ p * A ω ^ p ∂μ) ≤ ENNReal.ofReal C * S)
    (hR : (∫⁻ ω, X ω ^ p * B ω ^ p ∂μ) ≤
      2 * ENNReal.ofReal (C ^ (3 : ℕ) * p * γ) ^ p * S) :
    (∫⁻ ω, X ω ^ p * A ω ^ (p - q) * B ω ^ q ∂μ) ≤
      ENNReal.ofReal (2 * C ^ (4 : ℕ) * Real.sqrt (q * γ)) ^ q * S := by
  have hq₀ := zero_lt_one.trans_le hq
  have hp := hq₀.trans_le hqp
  have hC₀ := zero_le_one.trans hC
  have hC₁ : 1 ≤ ENNReal.ofReal C := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC
  let a := (p - q) / p
  let b := q / p
  let K := ENNReal.ofReal (C ^ (3 : ℕ) * p * γ)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hqp) hp.le
  have hb : 0 ≤ b := div_nonneg hq₀.le hp.le
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, sub_add_cancel, div_self hp.ne']
  have ha₁ : a ≤ 1 := by linarith only [hab, hb]
  have hb₁ : b ≤ 1 := by linarith only [hab, ha]
  have hpb : p * b = q := by dsimp [b]; field_simp
  have hsmall : p * γ ≤ Real.sqrt (q * γ) := by
    refine (Real.le_sqrt (mul_nonneg hp.le hγ) (mul_nonneg hq₀.le hγ)).2 ?_
    have h := mul_le_mul_of_nonneg_right hrange hγ
    nlinarith only [h, mul_le_mul_of_nonneg_right hq hγ]
  have hK : 2 * ENNReal.ofReal C * K ≤ ENNReal.ofReal (2 * C ^ (4 : ℕ) * Real.sqrt (q * γ)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hC₀)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (2 * C ^ (4 : ℕ)) * (p * γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  calc
    _ ≤ (ENNReal.ofReal C * S) ^ a * (2 * K ^ p * S) ^ b :=
      (so_lintegral_mixed_le hX hA hB hq₀ hqp).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow hη ha) (ENNReal.rpow_le_rpow hR hb))
    _ = ((2 : ℝ≥0∞) ^ b * ENNReal.ofReal C ^ a) * K ^ q * S := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb,
        ENNReal.mul_rpow_of_nonneg _ _ hb, ← ENNReal.rpow_mul, hpb]
      calc
        _ = ((2 : ℝ≥0∞) ^ b * ENNReal.ofReal C ^ a) * K ^ q * (S ^ a * S ^ b) := by ac_rfl
        _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
    _ ≤ (2 * ENNReal.ofReal C) ^ q * K ^ q * S := by
      refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
      exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (hb₁.trans hq))
        (ENNReal.rpow_le_rpow_of_exponent_le hC₁ (ha₁.trans hq))
    _ ≤ _ := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hK hq₀.le) le_rfl

end AnomalousScaling.SecondOrder
