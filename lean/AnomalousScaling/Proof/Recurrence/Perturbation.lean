module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The second-order remainder in the parent observation

Hölder and Minkowski control the cost of adding the remainder whose (L^p)
norm has a factor (pγ). The factor (1+Cpγ) may be raised to order (p)
because (p^2γ ≤ 1).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Proof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Uniform estimate for the mean-value bound used for the last term of the expansion. -/
theorem recurrence_lintegral_perturbation {p γ C D : ℝ} (hp : 2 ≤ p) (hγ : 0 ≤ γ)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hsmall : p ^ 2 * γ ≤ 1)
    {R W : Ω → ℝ≥0∞} (hR : AEMeasurable R μ) (hW : AEMeasurable W μ)
    {S : ℝ≥0∞} (hRp : (∫⁻ ω, R ω ^ p ∂μ) ≤ ENNReal.ofReal C * S)
    (hWp : (∫⁻ ω, W ω ^ p ∂μ) ≤ ENNReal.ofReal ((D * p * γ) ^ p) * S) :
    (∫⁻ ω, W ω * (R ω + W ω) ^ (p - 1) ∂μ) ≤
      ENNReal.ofReal (C * D * Real.exp D * (p * γ)) * S := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hpinv : 0 ≤ 1 / p := by positivity
  let c : ℝ≥0∞ := ENNReal.ofReal C
  let w : ℝ≥0∞ := ENNReal.ofReal (D * p * γ)
  let t : ℝ≥0∞ := S ^ (1 / p)
  let b : ℝ≥0∞ := c ^ (1 / p)
  have hc : 1 ≤ c := by
    change 1 ≤ ENNReal.ofReal C
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC
  have hb : 1 ≤ b := by
    simpa only [b, ENNReal.one_rpow] using ENNReal.rpow_le_rpow hc hpinv
  have hRnorm : (∫⁻ ω, R ω ^ p ∂μ) ^ (1 / p) ≤ b * t := by
    exact (ENNReal.rpow_le_rpow hRp hpinv).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hpinv)
  have hWnorm : (∫⁻ ω, W ω ^ p ∂μ) ^ (1 / p) ≤ w * t := by
    refine (ENNReal.rpow_le_rpow hWp hpinv).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpinv, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hNorm : (∫⁻ ω, (R ω + W ω) ^ p ∂μ) ^ (1 / p) ≤ b * (1 + w) * t := by
    refine (ENNReal.lintegral_Lp_add_le hR hW (by linarith)).trans ?_
    refine (add_le_add hRnorm hWnorm).trans ?_
    rw [← add_mul, mul_add, mul_one]
    exact mul_le_mul' (add_le_add (le_refl b) (show w ≤ b * w by simpa only [one_mul] using
      (mul_le_mul' hb (le_refl w)))) le_rfl
  have hExp : (1 + w) ^ (p - 1) ≤ ENNReal.ofReal (Real.exp D) := by
    have hw : 0 ≤ D * p * γ := by positivity
    have hbound : (1 + D * p * γ) ^ (p - 1) ≤ Real.exp D := by
      calc
        _ ≤ Real.exp (D * p * γ) ^ (p - 1) :=
          Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (D * p * γ)]) hp1
        _ ≤ _ := by
          rw [← Real.exp_mul, Real.exp_le_exp]
          calc
            _ ≤ D * p * γ * p := mul_le_mul_of_nonneg_left (by linarith) hw
            _ = D * (p ^ 2 * γ) := by ring
            _ ≤ D := mul_le_of_le_one_right hD hsmall
    have he : 1 + w = ENNReal.ofReal (1 + D * p * γ) := by
      rw [ENNReal.ofReal_add zero_le_one hw, ENNReal.ofReal_one]
    rw [he, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1]
    exact ENNReal.ofReal_le_ofReal hbound
  have hB : b ^ (p - 1) ≤ c := by
    have he : (1 / p) * (p - 1) ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp0, one_mul]
      linarith
    dsimp [b]
    rw [← ENNReal.rpow_mul]
    exact (ENNReal.rpow_le_rpow_of_exponent_le hc he).trans_eq (ENNReal.rpow_one _)
  let q := p / (p - 1)
  have hH : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    dsimp [q]
    field_simp [show p - 1 ≠ 0 by linarith]
    ring
  have hq : 1 / q = (1 / p) * (p - 1) := by
    dsimp [q]
    field_simp [show p - 1 ≠ 0 by linarith]
  have hT : t * t ^ (p - 1) = S := by
    dsimp [t]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ hpinv (mul_nonneg hpinv hp1),
      show 1 / p + 1 / p * (p - 1) = 1 by field_simp; ring, ENNReal.rpow_one]
  calc
    _ ≤ (∫⁻ ω, W ω ^ p ∂μ) ^ (1 / p) * (∫⁻ ω, (R ω + W ω) ^ p ∂μ) ^ (1 / q) :=
      ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hH hW (hR.add hW)
    _ ≤ w * t * (b * (1 + w) * t) ^ (p - 1) := by
      rw [hq, ENNReal.rpow_mul]
      exact mul_le_mul' hWnorm (ENNReal.rpow_le_rpow hNorm hp1)
    _ = b ^ (p - 1) * w * (1 + w) ^ (p - 1) * S := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ENNReal.mul_rpow_of_nonneg _ _ hp1]
      calc
        _ = b ^ (p - 1) * w * (1 + w) ^ (p - 1) * (t * t ^ (p - 1)) := by ac_rfl
        _ = _ := by rw [hT]
    _ ≤ c * w * ENNReal.ofReal (Real.exp D) * S :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' hB le_rfl) hExp) le_rfl
    _ = _ := by
      dsimp [c, w]
      rw [← ENNReal.ofReal_mul (show 0 ≤ C by linarith), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end AnomalousScaling.Proof
