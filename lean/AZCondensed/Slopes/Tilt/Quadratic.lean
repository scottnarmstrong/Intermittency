module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AZCondensed.Frozen.Defs.blockLength
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Extracting the quadratic term from the inflated norm. -/

public section

namespace AZCondensed.Slopes

private theorem tilt_scaled_order_le {γ p C₀ : ℝ} (hC₀ : 256 ≤ C₀)
    (hγ : 0 < γ) (hγ' : γ ≤ C₀⁻¹) (hp : 2 ≤ p)
    (hrange : p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹) :
    p * Real.sqrt γ ≤ 1 / 8 := by
  have hc : 0 < C₀ := by linarith
  have hi : C₀⁻¹ ≤ 1 / 256 := by
    simpa only [one_div] using (inv_le_inv₀ hc (by norm_num)).2 hC₀
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ
      (by linarith only [hγ', hi])
    have hpos : 0 < blockLength γ :=
      Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 hlog.ne))
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  have hs : p ^ 2 * γ ≤ C₀⁻¹ := by
    exact (le_mul_of_one_le_right (by positivity) hh).trans hrange
  have hsq : (p * Real.sqrt γ) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hγ.le]
    linarith only [hs, hi]
  exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq

/-- Proposition 8.3 (quadratic convexity). The inflated norm supplies the quadratic factor uniformly
in the vector length and error. -/
theorem rpow_inflated_norm_ge {γ p C₀ : ℝ} (hC₀ : 256 ≤ C₀)
    (hγ : 0 < γ) (hγ' : γ ≤ C₀⁻¹) (hp : 2 ≤ p)
    (hrange : p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹)
    {a Y : ℝ} (ha : 0 ≤ a) (hY : 0 ≤ Y) :
    Y * (a + Y) ^ (p / 2 - 1) / (8 * Real.sqrt γ) ≤
      (a + Y / (2 * p * Real.sqrt γ)) ^ (p / 2) := by
  have hs := tilt_scaled_order_le hC₀ hγ hγ' hp hrange
  have hg := Real.sqrt_pos.2 hγ
  have hp0 : 0 < p := by linarith
  have hd : 0 < 2 * p * Real.sqrt γ := by positivity
  have hsum : 0 ≤ a + Y := add_nonneg ha hY
  rcases hsum.eq_or_lt with hzero | hpos
  · have hY0 : Y = 0 := by linarith
    simp [hY0, Real.rpow_nonneg ha]
  let t := (Y / (2 * p * Real.sqrt γ) - Y) / (a + Y)
  have ht : 0 ≤ t := by
    apply div_nonneg _ hpos.le
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hd).2
    nlinarith only [hs, hY]
  have hbase : a + Y / (2 * p * Real.sqrt γ) = (a + Y) * (1 + t) := by
    dsimp [t]
    field_simp
    ring
  have htangent := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ t)
    (show 1 ≤ p / 2 by linarith)
  have hs' : 1 / (8 * Real.sqrt γ) ≤ p / 2 * (1 / (2 * p * Real.sqrt γ) - 1) := by
    have he : p / 2 * (1 / (2 * p * Real.sqrt γ) - 1) =
        (1 - 2 * p * Real.sqrt γ) / (4 * Real.sqrt γ) := by
      field_simp
      ring
    rw [he]
    apply (div_le_div_iff₀ (by positivity : 0 < 8 * Real.sqrt γ)
      (by positivity : 0 < 4 * Real.sqrt γ)).2
    nlinarith only [hs, hg, mul_nonneg (show 0 ≤ 1 / 8 - p * Real.sqrt γ by linarith) hg.le]
  rw [hbase, Real.mul_rpow hpos.le (by positivity : 0 ≤ 1 + t)]
  calc
    _ = (1 / (8 * Real.sqrt γ)) * (Y * (a + Y) ^ (p / 2 - 1)) := by ring
    _ ≤ (p / 2 * (1 / (2 * p * Real.sqrt γ) - 1)) *
        (Y * (a + Y) ^ (p / 2 - 1)) :=
      mul_le_mul_of_nonneg_right hs' (mul_nonneg hY (Real.rpow_nonneg hsum _))
    _ = (a + Y) ^ (p / 2) * (p / 2 * t) := by
      rw [show (a + Y) ^ (p / 2) = (a + Y) ^ (p / 2 - 1) * (a + Y) by
        rw [← Real.rpow_add_one hpos.ne']; congr 1; ring]
      dsimp [t]
      field_simp
    _ ≤ (a + Y) ^ (p / 2) * (1 + p / 2 * t) := by gcongr; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left htangent (Real.rpow_nonneg hsum _)

end AZCondensed.Slopes
