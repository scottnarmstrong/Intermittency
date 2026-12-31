module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Conversion from the integer depth to the physical increment radius. -/

public section

open Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- A radius below the upper end of a depth interval belongs to one of the subsequent intervals. -/
theorem inc_exists_radius_depth {r : ℝ} (hr : 0 < r) {L : ℤ} (hL : r < (3 : ℝ) ^ (-L)) :
    ∃ N : ℤ, L ≤ N ∧ (3 : ℝ) ^ (-N - 1) ≤ r ∧ r < (3 : ℝ) ^ (-N) := by
  obtain ⟨k, hk₁, hk₂⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 3)
  refine ⟨-k - 1, ?_, ?_, ?_⟩
  · have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 (hk₁.trans_lt hL)
    omega
  · simpa only [show -(-k - 1) - 1 = k by omega] using hk₁
  · simpa only [show -(-k - 1) = k + 1 by omega] using hk₂

/-- The order-p growth limit absorbs a fixed prefactor in the upper increment estimate. -/
theorem inc_structure_upper_rate (S : ℕ → ℝ≥0∞) {ξ C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hS : ∀ n, 0 < S n ∧ S n < ⊤)
    (hlim : Tendsto (fun n : ℕ ↦ Real.logb 3 (S n).toReal / ((n : ℝ) + 2)) atTop (𝓝 ξ)) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal C * S n ≤ ENNReal.ofReal ((3 : ℝ) ^ ((ξ + ε) * ((n : ℝ) + 2))) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hC0 := tendsto_const_nhds (x := Real.logb 3 C) |>.div_atTop hn
  have hs : Tendsto (fun n : ℕ ↦ (Real.logb 3 C + Real.logb 3 (S n).toReal) / ((n : ℝ) + 2))
      atTop (𝓝 ξ) := by simpa only [add_div, zero_add] using hC0.add hlim
  filter_upwards [hs.eventually (gt_mem_nhds (lt_add_of_pos_right ξ hε))] with n hh
  have hSn : 0 < (S n).toReal := ENNReal.toReal_pos (hS n).1.ne' (hS n).2.ne
  rw [← ENNReal.ofReal_toReal (hS n).2.ne, ← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 3) (mul_pos hC hSn)).1
  rw [Real.logb_mul hC.ne' hSn.ne']
  exact (div_le_iff₀ (by positivity)).1 hh.le

/-- Monotonicity of negative powers converts the bounds at the two ends of a triadic interval. -/
theorem inc_radius_power_bounds {r a b p : ℝ} {N : ℤ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : (3 : ℝ) ^ (-N - 1) ≤ r) (hhi : r ≤ (3 : ℝ) ^ (-N)) :
    r ^ (p - a) ≤ r ^ p * (3 : ℝ) ^ (a * ((N : ℝ) + 1)) ∧
      r ^ p * (3 : ℝ) ^ (b * (N : ℝ)) ≤ r ^ (p - b) := by
  constructor
  · rw [Real.rpow_sub hr]
    have H := Real.rpow_le_rpow_of_nonpos (zpow_pos (by norm_num : (0 : ℝ) < 3) _) hlo (neg_nonpos.2 ha)
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), Int.cast_sub, Int.cast_neg, Int.cast_one,
      show (-(N : ℝ) - 1) * -a = a * ((N : ℝ) + 1) by ring, Real.rpow_neg hr.le] at H
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hr.le _)
  · rw [Real.rpow_sub hr]
    have H := Real.rpow_le_rpow_of_nonpos hr hhi (neg_nonpos.2 hb)
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), Int.cast_neg,
      show -(N : ℝ) * -b = b * (N : ℝ) by ring, Real.rpow_neg hr.le] at H
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hr.le _)

end IntermittentField
