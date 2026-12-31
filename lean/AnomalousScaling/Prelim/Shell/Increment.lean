module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.Real.Sqrt

/-!
# The one-shell increment modulus on a smaller cube

AZ 09-two-level, lines 409–411, uses the logarithmic modulus of Lemma 5.9(a)
at distances bounded by `√d * 3^(L-k)` in rescaled coordinates.
-/

public section

open scoped Real

namespace AnomalousScaling.Prelim.Shell

private theorem shellModulus_le_of_le {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hle : r ≤ R) :
    r * (1 + log⁺ r⁻¹) ≤ R * (1 + log⁺ R⁻¹) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_nonneg hR.le (add_nonneg zero_le_one Real.posLog_nonneg)
  have hdiv : 0 < R / r := div_pos hR h
  have hlog : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div h).2 hle)
  have hexp : log⁺ r⁻¹ ≤ log⁺ R⁻¹ + Real.log (R / r) := by
    rw [Real.posLog_apply, max_le_iff]
    refine ⟨add_nonneg Real.posLog_nonneg hlog, ?_⟩
    rw [Real.log_inv, Real.log_div hR.ne' h.ne']
    have hp : Real.log R⁻¹ ≤ log⁺ R⁻¹ := le_max_right _ _
    rw [Real.log_inv] at hp
    linarith only [hp]
  have hbound : r * Real.log (R / r) ≤ R - r := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hdiv) h.le
    rwa [mul_sub, mul_one, mul_comm r (R / r), div_mul_cancel₀ _ h.ne'] at hh
  calc
    r * (1 + log⁺ r⁻¹) ≤ r * (1 + log⁺ R⁻¹ + Real.log (R / r)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hexp]) h.le
    _ = r * (1 + log⁺ R⁻¹) + r * Real.log (R / r) := mul_add _ _ _
    _ ≤ r * (1 + log⁺ R⁻¹) + (R - r) := add_le_add (le_refl _) hbound
    _ ≤ R * (1 + log⁺ R⁻¹) := by
      have hh := mul_nonneg (sub_nonneg.2 hle) (Real.posLog_nonneg (x := R⁻¹))
      linarith only [hh]

/-- At scale gap `k-L`, the logarithmic modulus is at most a dimension-dependent
constant times `(1+k-L) * 3^(-(k-L))`. The bound includes coincident points. -/
theorem shellModulus_le_scaleGap (d : ℕ) [NeZero d] {k L : ℤ} (hL : L ≤ k) {r : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ √(d : ℝ) * (3 : ℝ) ^ (L - k)) :
    r * (1 + log⁺ r⁻¹) ≤
      2 * √(d : ℝ) * (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L)) := by
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hs : 1 ≤ √(d : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd
  let R := √(d : ℝ) * (3 : ℝ) ^ (L - k)
  have hR : 0 < R := mul_pos (zero_lt_one.trans_le hs) (zpow_pos h3 _)
  have hinv : R⁻¹ ≤ (3 : ℝ) ^ (k - L) := by
    dsimp only [R]
    rw [mul_inv, ← zpow_neg, neg_sub]
    exact mul_le_of_le_one_left (zpow_nonneg h3.le _) (inv_le_one_of_one_le₀ hs)
  have hn : (0 : ℝ) ≤ ((k - L : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hL
  have hlog : log⁺ R⁻¹ ≤ 2 * ((k - L : ℤ) : ℝ) := by
    refine (Real.posLog_le_posLog ((by norm_num : (-1 : ℝ) ≤ 0).trans (inv_nonneg.2 hR.le)) hinv).trans ?_
    have hp : 1 ≤ (3 : ℝ) ^ (k - L) := one_le_zpow₀ (by norm_num) (sub_nonneg.2 hL)
    rw [Real.posLog_eq_log (by rwa [abs_of_pos (zpow_pos h3 _)]), Real.log_zpow]
    have hlog3 := Real.log_le_sub_one_of_pos h3
    linarith only [mul_le_mul_of_nonneg_left hlog3 hn]
  refine (shellModulus_le_of_le hr hR hle).trans ?_
  rw [neg_sub]
  calc
    R * (1 + log⁺ R⁻¹) ≤ R * (2 * (1 + ((k - L : ℤ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog]) hR.le
    _ = _ := by dsimp only [R]; ring

end AnomalousScaling.Prelim.Shell
