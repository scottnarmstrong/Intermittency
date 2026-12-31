module

public import SpontaneousStochasticity.Bilinear.CellScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The powers of viscosity furnished by the two spatial estimates -/

public section

namespace SpontaneousStochasticity.Bilinear

/-- Convert the boundary layer scale gain of sections/06-rate.tex:367
using the chosen integer cell scale. -/
theorem bilinear_boundary_power_le {κ₁ ν β : ℝ} (hκ₁ : 0 < κ₁) (hν : 0 < ν)
    (hν₁ : ν ≤ 1) (hβ : β ≤ 1 / 4) (M : ℤ) :
    let n := M - ⌊(κ₁ / 4) * Real.logb 3 ν⁻¹⌋
    (3 : ℝ) ^ (-(1 - 2 * β) * ((M - n : ℤ) : ℝ)) ≤
      Real.sqrt 3 * ν ^ (κ₁ / 8) := by
  intro n
  have h := bilinear_cellScale_bounds hκ₁ hν hν₁ M
  change n ≤ M ∧ (3 : ℝ) ^ (n - M) ≤ 3 * ν ^ (κ₁ / 4) ∧ _ at h
  have hdelta : 0 ≤ ((M - n : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr h.1
  have hexp : -(1 - 2 * β) * ((M - n : ℤ) : ℝ) ≤ ((n - M : ℤ) : ℝ) * (1 / 2) := by
    have hs := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - 2 * β by linarith only [hβ])
      hdelta
    rw [Int.cast_sub] at hs
    push_cast
    linarith only [hs]
  calc
    _ ≤ (3 : ℝ) ^ (((n - M : ℤ) : ℝ) * (1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((3 : ℝ) ^ (n - M)) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_intCast]
    _ ≤ (3 * ν ^ (κ₁ / 4)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (zpow_nonneg (by norm_num) _) h.2.1 (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hν.le _), ← Real.sqrt_eq_rpow,
        ← Real.rpow_mul hν.le]
      congr 2
      ring

/-- Convert the inverse cell scale and the pairing moment into the
interior power in sections/06-rate.tex:396. -/
theorem bilinear_interior_power_le {κ₁ ν : ℝ} (hκ₁ : 0 < κ₁) (hν : 0 < ν)
    (hν₁ : ν ≤ 1) (M : ℤ) :
    let n := M - ⌊(κ₁ / 4) * Real.logb 3 ν⁻¹⌋
    ((3 : ℝ) ^ (-n)) ^ 2 * ν ^ κ₁ ≤ ((3 : ℝ) ^ (-M)) ^ 2 * ν ^ (κ₁ / 2) := by
  intro n
  have h := (bilinear_cellScale_bounds hκ₁ hν hν₁ M).2.2.1
  change (3 : ℝ) ^ (-n) ≤ (3 : ℝ) ^ (-M) * ν ^ (-(κ₁ / 4)) at h
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) h 2)
    (Real.rpow_nonneg hν.le _)).trans_eq ?_
  rw [mul_pow, mul_assoc, ← Real.rpow_natCast (ν ^ (-(κ₁ / 4))) 2,
    ← Real.rpow_mul hν.le, ← Real.rpow_add hν]
  congr 2
  push_cast
  ring

end SpontaneousStochasticity.Bilinear
