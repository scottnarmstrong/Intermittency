module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The high powers in the chain

The two-factor Hölder inequality and the conversion from the scale `√(pγ)`
to `√(qγ)` in AZ `sections/11-second-order.tex:235-247`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- The factor lost in converting the slope moment from order `p` to `q` can be
charged to a remainder exponent `u > p / 2`. -/
theorem so_sqrt_order_rpow_le {p q u γ : ℝ} (hγ : 0 < γ) (hq : 0 < q)
    (hqp : q ≤ p) (hu : p / 2 < u) :
    Real.sqrt (p * γ) ^ q ≤ (2 : ℝ) ^ u * Real.sqrt (q * γ) ^ q := by
  have hp := hq.trans_le hqp
  have hratio : 0 < p / q := div_pos hp hq
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa only [show 1 - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] using
      (Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num))
  have hlog : Real.log (p / q) ≤ (p / q) / 2 := by
    have h := Real.log_le_sub_one_of_pos (half_pos hratio)
    rw [Real.log_div hratio.ne' two_ne_zero] at h
    linarith only [h, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he : (q / 2) * Real.log (p / q) ≤ u * Real.log 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hlog (half_pos hq).le
    have h₂ : q / 2 * (p / q / 2) = p / 4 := by
      field_simp
      norm_num
    rw [h₂] at h₁
    exact h₁.trans ((show p / 4 ≤ u * (1 / 2 : ℝ) by linarith).trans
      (mul_le_mul_of_nonneg_left hlog₂ (by linarith only [hp, hu])))
  have he' : Real.sqrt (p / q) ^ q ≤ (2 : ℝ) ^ u := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hratio.le,
      Real.rpow_def_of_pos hratio, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.mpr (by convert he using 1 <;> ring)
  rw [show p * γ = (p / q) * (q * γ) by field_simp,
    Real.sqrt_mul hratio.le, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-- The high-power Hölder split, with the original high-shell weight attached to the
remainder factor. -/
theorem so_lintegral_high_power_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A W R S : Ω → ℝ≥0∞}
    (hA : AEMeasurable A μ) (hW : AEMeasurable W μ)
    (hR : AEMeasurable R μ) (hS : AEMeasurable S μ)
    {p q u : ℝ} (hq : 0 < q) (hu : 0 < u) (hup : u ≤ p - q) :
    (∫⁻ ω, W ω * R ω ^ u * (A ω ^ (p - u) * S ω ^ q) ∂μ) ≤
      (∫⁻ ω, W ω ^ (p / u) * R ω ^ p ∂μ) ^ (u / p) *
        (∫⁻ ω, A ω ^ p * S ω ^ (q * p / (p - u)) ∂μ) ^ ((p - u) / p) := by
  have hp : 0 < p := by linarith only [hq, hu, hup]
  have hpu : 0 < p - u := by linarith only [hq, hup]
  have hconj : (p / u).HolderConjugate (p / (p - u)) := by
    refine ⟨?_, div_pos hp hu, div_pos hp hpu⟩
    rw [inv_div, inv_div, ← add_div, show u + (p - u) = p by ring, div_self hp.ne', inv_one]
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    (hW.mul (hR.pow_const u)) ((hA.pow_const (p - u)).mul (hS.pow_const q))
  have h₁ (ω : Ω) : ((W * fun x ↦ R x ^ u) ω) ^ (p / u) = W ω ^ (p / u) * R ω ^ p := by
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp.le hu.le), ← ENNReal.rpow_mul,
      show u * (p / u) = p by field_simp]
  have h₂ (ω : Ω) : ((fun x ↦ A x ^ (p - u)) * fun x ↦ S x ^ q) ω ^ (p / (p - u)) =
      A ω ^ p * S ω ^ (q * p / (p - u)) := by
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp.le hpu.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (p - u) * (p / (p - u)) = p by field_simp, mul_div_assoc]
  simp only [h₁, h₂] at H
  simpa only [Pi.mul_apply, one_div_div, one_mul] using H

end AnomalousScaling.SecondOrder
