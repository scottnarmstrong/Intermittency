module

public import SpontaneousStochasticity.Bilinear.RegionalPowers
public import Mathlib.MeasureTheory.Measure.Basic

/-! # The bad-depth event for the boundary layer -/

public section

namespace SpontaneousStochasticity.Bilinear

open MeasureTheory
open scoped ENNReal

/-- Convert the depth tail at alpha = 1 - beta into the probability bound
in sections/06-rate.tex:369–372. -/
theorem bilinear_boundary_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {C κ₁ ν : ℝ} (hC : 1 ≤ C) (hκ₁ : 0 < κ₁) (hν : 0 < ν)
    (hν₁ : ν ≤ 1) (M : ℤ)
    (htail : ∀ l : ℕ, μ {ω | l ≤ X ω} ≤
      ENNReal.ofReal (C * Real.exp (-C * ((l : ℝ) - C)))) :
    let n := M - ⌊(κ₁ / 4) * Real.logb 3 ν⁻¹⌋
    6 ≤ M - n →
      μ {ω | M - n - 3 < (X ω : ℤ)} ≤
        ENNReal.ofReal (C * Real.exp (C * (3 + C)) * Real.sqrt 3 * ν ^ (κ₁ / 8)) := by
  intro n hn
  let l := (M - n - 3).toNat
  have hl : (l : ℤ) = M - n - 3 := Int.toNat_of_nonneg (by omega)
  have hl' : (l : ℝ) = ((M - n : ℤ) : ℝ) - 3 := by exact_mod_cast hl
  have hsub : {ω | M - n - 3 < (X ω : ℤ)} ⊆ {ω | l ≤ X ω} := by
    intro ω hω
    change l ≤ X ω
    exact_mod_cast (hl.symm ▸ (le_of_lt hω : M - n - 3 ≤ (X ω : ℤ)))
  refine (measure_mono hsub).trans ((htail l).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [hl', show -C * (((M - n : ℤ) : ℝ) - 3 - C) =
    C * (3 + C) + -C * ((M - n : ℤ) : ℝ) by ring, Real.exp_add, ← mul_assoc]
  have hlog : Real.log 3 / 2 ≤ C := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith only [h, hC]
  have hmn : 0 ≤ ((M - n : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ M - n by omega)
  have hpow : Real.exp (-C * ((M - n : ℤ) : ℝ)) ≤
      (3 : ℝ) ^ (-(1 - 2 * (1 / 4 : ℝ)) * ((M - n : ℤ) : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hlog hmn
    linarith only [h]
  rw [mul_assoc (C * Real.exp (C * (3 + C)))]
  exact mul_le_mul_of_nonneg_left (hpow.trans (bilinear_boundary_power_le hκ₁ hν hν₁ le_rfl M))
    (mul_nonneg (zero_le_one.trans hC) (Real.exp_nonneg _))

end SpontaneousStochasticity.Bilinear
