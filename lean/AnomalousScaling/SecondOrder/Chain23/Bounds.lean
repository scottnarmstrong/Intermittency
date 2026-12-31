module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import AnomalousScaling.SecondOrder.Chain1.Interpolation
import AnomalousScaling.SecondOrder.Chain23.High
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Moment interpolation in Steps 2 and 3

The low-shell observation weights a moment of the coarse slope. The extremal
moments with exponents `0` and `2p` on the slope majorant control all the
intermediate orders used in AZ `sections/11-second-order.tex:200-247`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Weighted interpolation of the moment of the nonnegative majorant. -/
theorem so_chain_weighted_majorant_power_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A Z : Ω → ℝ≥0∞} (hA : AEMeasurable A μ) (hZ : AEMeasurable Z μ)
    {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (htp : t ≤ p) {C S : ℝ≥0∞}
    (h₀ : (∫⁻ ω, A ω ∂μ) ≤ S)
    (hp' : (∫⁻ ω, A ω * Z ω ^ p ∂μ) ≤ C ^ p * S) :
    (∫⁻ ω, A ω * Z ω ^ t ∂μ) ≤ C ^ t * S := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa only [ENNReal.rpow_zero, one_mul, mul_one] using h₀
  let X := fun ω ↦ A ω ^ (1 / p)
  have he (ω : Ω) : X ω ^ p = A ω := by
    rw [show X ω = A ω ^ (1 / p) from rfl, one_div, ENNReal.rpow_inv_rpow hp.ne']
  let a := (p - t) / p
  let b := t / p
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 htp) hp.le
  have hb : 0 ≤ b := div_nonneg ht.le hp.le
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, sub_add_cancel, div_self hp.ne']
  have hpb : p * b = t := by dsimp [b]; field_simp
  have H := so_lintegral_mixed_le (X := X) (A := fun _ ↦ 1) (B := Z)
    (hA.pow_const _) aemeasurable_const hZ ht htp
  simp only [he, ENNReal.one_rpow, mul_one] at H
  calc
    _ ≤ S ^ a * (C ^ p * S) ^ b :=
      H.trans (mul_le_mul' (ENNReal.rpow_le_rpow h₀ ha) (ENNReal.rpow_le_rpow hp' hb))
    _ = C ^ t * S := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hb, ← ENNReal.rpow_mul, hpb,
        ← mul_assoc, mul_comm (S ^ a) (C ^ t), mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]

/-- Cancellation of the two structure-function square roots in Step 2. -/
theorem so_chain_low_constants {A B C K D S : ℝ≥0∞} {q u : ℝ}
    (hq : 0 ≤ q) (hA : A ≤ C ^ (2 * q) * S) (hB : B ≤ D ^ (2 * u) * S) :
    C * K ^ q * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤ C * (C * K) ^ q * D ^ u * S := by
  refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hA (by norm_num)))
    (ENNReal.rpow_le_rpow hB (by norm_num))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (2 * q) * (1 / 2) = q by ring, show (2 * u) * (1 / 2) = u by ring,
    ENNReal.mul_rpow_of_nonneg _ _ hq]
  calc
    _ = C * (C ^ q * K ^ q) * D ^ u * (S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        ENNReal.rpow_one]

/-- Constant bookkeeping for Step 3, including the charge of the order conversion to the
large remainder exponent. -/
theorem so_chain_high_constants {A B S : ℝ≥0∞} {p q u C γ : ℝ}
    (hC : 1 ≤ C) (hγ : 0 < γ) (hq : 0 < q) (hu : p / 2 < u) (hup : u ≤ p - q)
    (hp : 0 < p)
    (hA : A ≤ ENNReal.ofReal C * ENNReal.ofReal (C * Real.sqrt (p * γ)) ^ p * S)
    (hB : B ≤ ENNReal.ofReal (C ^ (2 : ℕ) * Real.sqrt (p * γ)) ^ (q * p / (p - u)) * S) :
    A ^ (u / p) * B ^ ((p - u) / p) ≤
      ENNReal.ofReal C * ENNReal.ofReal (C ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q *
        ENNReal.ofReal (2 * C * Real.sqrt (p * γ)) ^ u * S := by
  let a := u / p
  let b := (p - u) / p
  have hu₀ : 0 < u := by linarith only [hu, hp]
  have hpu : 0 < p - u := by linarith only [hq, hup]
  have hqp : q ≤ p := by linarith only [hu₀, hup]
  have ha : 0 ≤ a := div_nonneg hu₀.le hp.le
  have hb : 0 ≤ b := div_nonneg hpu.le hp.le
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, show u + (p - u) = p by ring, div_self hp.ne']
  have ha₁ : a ≤ 1 := by linarith only [hab, hb]
  have hpa : p * a = u := by dsimp [a]; field_simp
  have htb : (q * p / (p - u)) * b = q := by dsimp [b]; field_simp
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hC₁ : 1 ≤ ENNReal.ofReal C := ENNReal.one_le_ofReal.2 hC
  let X := ENNReal.ofReal (C * Real.sqrt (p * γ))
  let Y := ENNReal.ofReal (C ^ (2 : ℕ) * Real.sqrt (p * γ))
  let Y' := ENNReal.ofReal (C ^ (2 : ℕ) * Real.sqrt (q * γ))
  have hconv : Y ^ q ≤ Y' ^ q * (2 : ℝ≥0∞) ^ u := by
    dsimp only [Y, Y']
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hu₀.le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (sq_nonneg _) (Real.sqrt_nonneg _),
      Real.mul_rpow (sq_nonneg _) (Real.sqrt_nonneg _), mul_assoc,
      mul_comm (Real.sqrt (q * γ) ^ q)]
    exact mul_le_mul_of_nonneg_left (so_sqrt_order_rpow_le hγ hq hqp hu) (by positivity)
  have hX : (2 : ℝ≥0∞) * X = ENNReal.ofReal (2 * C * Real.sqrt (p * γ)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  calc
    _ ≤ (ENNReal.ofReal C * X ^ p * S) ^ a * (Y ^ (q * p / (p - u)) * S) ^ b :=
      mul_le_mul' (ENNReal.rpow_le_rpow hA ha) (ENNReal.rpow_le_rpow hB hb)
    _ = ENNReal.ofReal C ^ a * Y ^ q * X ^ u * S := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ ha,
        ENNReal.mul_rpow_of_nonneg _ _ hb, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hpa, htb]
      calc
        _ = ENNReal.ofReal C ^ a * Y ^ q * X ^ u * (S ^ a * S ^ b) := by ac_rfl
        _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C * (Y' ^ q * (2 : ℝ≥0∞) ^ u) * X ^ u * S := by
      refine mul_le_mul' (mul_le_mul' (mul_le_mul' ?_ hconv) le_rfl) le_rfl
      exact (ENNReal.rpow_le_rpow_of_exponent_le hC₁ ha₁).trans_eq (ENNReal.rpow_one _)
    _ = ENNReal.ofReal C * Y' ^ q * ENNReal.ofReal (2 * C * Real.sqrt (p * γ)) ^ u * S := by
      rw [← hX, ENNReal.mul_rpow_of_nonneg _ _ hu₀.le]
      ac_rfl

end AnomalousScaling.SecondOrder
