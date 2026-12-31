module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-! # Cell scale for the killed resolvent comparison -/

public section

namespace SpontaneousStochasticity.Bilinear

/-- The two scale bounds and the coarse-case threshold for the choice of cell
scale in sections/06-rate.tex:336–348. -/
theorem bilinear_cellScale_bounds {κ₁ ν : ℝ} (hκ₁ : 0 < κ₁) (hν : 0 < ν)
    (hν₁ : ν ≤ 1) (M : ℤ) :
    let κ₀ := κ₁ / 4
    let n := M - ⌊κ₀ * Real.logb 3 ν⁻¹⌋
    n ≤ M ∧ (3 : ℝ) ^ (n - M) ≤ 3 * ν ^ κ₀ ∧
      (3 : ℝ) ^ (-n) ≤ (3 : ℝ) ^ (-M) * ν ^ (-κ₀) ∧
      (M - n < 6 → (3 : ℝ) ^ (-6 / κ₀) < ν) := by
  intro κ₀ n
  have hκ : 0 < κ₀ := div_pos hκ₁ (by norm_num)
  let a := κ₀ * Real.logb 3 ν⁻¹
  let k : ℤ := ⌊a⌋
  have hn : n = M - k := rfl
  have hlo : (k : ℝ) ≤ a := Int.floor_le a
  have hhi : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hκ.le
    (Real.logb_nonneg (by norm_num) (one_le_inv₀ hν |>.2 hν₁)))
  have hp : (3 : ℝ) ^ a = ν ^ (-κ₀) := by
    rw [show a = Real.logb 3 ν⁻¹ * κ₀ from mul_comm _ _,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hν),
      Real.inv_rpow hν.le, Real.rpow_neg hν.le]
  have hpn : (3 : ℝ) ^ (-a) = ν ^ κ₀ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), hp, Real.rpow_neg hν.le, inv_inv]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [← Real.rpow_intCast, hn, Int.cast_sub, Int.cast_sub]
    calc
      (3 : ℝ) ^ ((M : ℝ) - (k : ℝ) - M) ≤ (3 : ℝ) ^ (1 - a) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hhi])
      _ = 3 * ν ^ κ₀ := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, hpn]
  · rw [← Real.rpow_intCast, ← Real.rpow_intCast, hn, Int.cast_neg, Int.cast_sub, Int.cast_neg]
    calc
      (3 : ℝ) ^ (-((M : ℝ) - k)) ≤ (3 : ℝ) ^ (-(M : ℝ) + a) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlo])
      _ = (3 : ℝ) ^ (-(M : ℝ)) * ν ^ (-κ₀) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), hp]
  · intro hn₆
    have hk₅ : k + 1 ≤ 6 := by omega
    have ha₆ : a < 6 := hhi.trans_le (by exact_mod_cast hk₅)
    have hlog : Real.logb 3 ν⁻¹ < 6 / κ₀ := by
      apply (lt_div_iff₀ hκ).mpr
      simpa only [a, mul_comm] using ha₆
    have hpow := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 3) (inv_pos.mpr hν)).mp hlog
    have hinv := (inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)
      hν).2 hpow
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)] at hinv
    simpa only [neg_div] using hinv

end SpontaneousStochasticity.Bilinear
