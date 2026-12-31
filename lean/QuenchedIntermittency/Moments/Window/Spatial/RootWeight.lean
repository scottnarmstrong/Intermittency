module

public import AnomalousScaling.Weighted.Weights.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The moments of the window weight

`sections/03-moments.tex:103` and `sections/12-order.tex`, Step 8.1 (ii). The rare-event threshold bounds the
exceptional branch pointwise by a fraction of the available Gaussian exponential.
-/

public section

open MeasureTheory AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- The moment of order `q ≥ 2` of `exp(a ψ²) Φ(ψ)` is at most `3^q`, when `ψ` has the Gaussian moment
with the coefficient `csg₀`, the rare-event bound holds at the order `q p`, and `q` times the two
exponential rates is at most `csg₀`. -/
theorem qiwin_root_weight_moment_of_order {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ψ : Ω → ℝ} (hψ : Measurable ψ) {csg₀ csg a θ CΦ p q : ℝ} (hcsg : 0 ≤ csg) (hθ : 0 ≤ θ)
    (hCΦ : 0 ≤ CΦ) (hq : 2 ≤ q) (hrate : a + csg / 128 ≤ csg₀ / q)
    (hrate' : a + csg / (2 * q) ≤ csg₀ / q)
    (hrare : CΦ ^ (q * p) * Real.exp (-(csg * θ ^ 2 / 2)) ≤ 1)
    (hgauss : ∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * ψ ω ^ 2)) ∂μ ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * ψ ω ^ 2) * phiWeight csg θ CΦ p (ψ ω)) ^ q ∂μ ≤
      (3 : ℝ≥0∞) ^ q := by
  have hq₀ : 0 < q := two_pos.trans_le hq
  have hcp : CΦ ^ p ≤ Real.exp (csg / (2 * q) * θ ^ 2) := by
    refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg hCΦ _) (Real.exp_nonneg _) hq₀).1 ?_
    rw [← Real.rpow_mul hCΦ, ← Real.exp_mul, mul_comm p,
      show csg / (2 * q) * θ ^ 2 * q = csg * θ ^ 2 / 2 by field_simp]
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hrare
  have hpoint (x : ℝ) : Real.exp (a * x ^ 2) * phiWeight csg θ CΦ p x ≤
      2 * Real.exp (csg₀ / q * x ^ 2) := by
    unfold phiWeight psiWeight
    rw [mul_add, two_mul]
    refine add_le_add ?_ ?_
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmax : max (x ^ 2 - θ ^ 2) 0 ≤ x ^ 2 :=
        max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hmax (show 0 ≤ csg / 128 by positivity),
        mul_le_mul_of_nonneg_right hrate (sq_nonneg x)]
    · split_ifs with h
      · refine (mul_le_mul_of_nonneg_left hcp (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ h.le 2)
          (show 0 ≤ csg / (2 * q) by positivity), mul_le_mul_of_nonneg_right hrate' (sq_nonneg x)]
      · rw [mul_zero]
        exact Real.exp_nonneg _
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (Real.exp (csg₀ * ψ ω ^ 2)) ∂μ := by
      refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (hpoint (ψ ω))) hq₀.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₀.le, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow zero_le_two (Real.exp_nonneg _), ← Real.exp_mul,
        show csg₀ / q * ψ ω ^ 2 * q = csg₀ * ψ ω ^ 2 by field_simp]
    _ ≤ ENNReal.ofReal (2 ^ q) * ENNReal.ofReal 2 := by
      rw [lintegral_const_mul _ (((hψ.pow_const 2).const_mul csg₀).exp.ennreal_ofReal),
        ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl hgauss
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 3,
        ENNReal.ofReal_rpow_of_pos three_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₂ : (2 : ℝ) ≤ (3 / 2) ^ q := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq)
        rw [Real.rpow_two]
        norm_num
      calc (2 : ℝ) ^ q * 2 ≤ 2 ^ q * (3 / 2) ^ q := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = 3 ^ q := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num

/-- The order-20 moment of `exp(csg ψ² / 1024) Φ(ψ)` is at most `3^20` under the
sub-Gaussian and rare-event bounds of Definition 5.1. -/
theorem qiwinB3_root_weight_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ψ : Ω → ℝ} (hψ : Measurable ψ) {csg θ CΦ p : ℝ} (hcsg : 0 ≤ csg) (hθ : 0 ≤ θ)
    (hCΦ : 0 ≤ CΦ) (hrare : CΦ ^ (20 * p) * Real.exp (-(csg * θ ^ 2 / 2)) ≤ 1)
    (hgauss : ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * ψ ω ^ 2)) ∂μ ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (csg / 1024 * ψ ω ^ 2) * phiWeight csg θ CΦ p (ψ ω)) ^
      (20 : ℕ) ∂μ ≤ (3 : ℝ≥0∞) ^ (20 : ℕ) := by
  have h := qiwin_root_weight_moment_of_order μ hψ (a := csg / 1024) (q := (20 : ℕ)) hcsg hθ hCΦ
    (by norm_num) (by push_cast; linarith only [hcsg]) (by push_cast; linarith only [hcsg])
    (by push_cast; exact hrare) hgauss
  simpa only [ENNReal.rpow_natCast] using h

end QuenchedIntermittency.Moments
