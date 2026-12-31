module

public import AZCondensed.Frozen.Defs.growthExponent
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar estimates for removing the earlier rung and taking logarithms -/

public section

open scoped ENNReal

namespace AZCondensed.Induction

private theorem abs_sub_one_le_two_mul_abs_log {s : ℝ} (hs : 0 < s) (hs₂ : s ≤ 2) :
    |s - 1| ≤ 2 * |Real.log s| := by
  rcases le_total s 1 with h | h
  · have hl := Real.log_le_sub_one_of_pos hs
    have hu := Real.log_nonpos hs.le h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos hu]
    linarith
  · have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv, ← one_div, div_sub_one hs.ne'] at hl
    have hdiv := (le_div_iff₀ hs).mp (show (1 - s) / s ≥ -Real.log s from hl)
    have hlog := Real.log_nonneg h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg hlog]
    nlinarith only [hdiv, mul_nonneg (sub_nonneg.mpr hs₂) hlog]

/-- Divide the moment ratio by the fresh clock and compare the earlier moment
with that clock times the preceding moment. -/
theorem normalized_ratio_error_le {x y z D b E : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hD : 0 ≤ D) (hzy : z ≤ 2 * y)
    (h : |x / y - Real.exp D - b * (z / y)| ≤ E) :
    |x / (Real.exp D * y) - 1 - b| ≤
      E + 2 * |b| * |Real.log (z / y) - D| := by
  have he : 0 < Real.exp D := Real.exp_pos _
  have he₁ : 1 ≤ Real.exp D := Real.one_le_exp hD
  have hdiv : |(x / y - Real.exp D - b * (z / y)) / Real.exp D| ≤ E := by
    rw [abs_div, abs_of_pos he]
    exact (div_le_self (abs_nonneg _) he₁).trans h
  have hs : 0 < z / (Real.exp D * y) := div_pos hz (mul_pos he hy)
  have hs₂ : z / (Real.exp D * y) ≤ 2 := (div_le_iff₀ (mul_pos he hy)).mpr
    (hzy.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr he₁) hy.le]))
  have hlog : Real.log (z / (Real.exp D * y)) = Real.log (z / y) - D := by
    rw [show z / (Real.exp D * y) = (z / y) / Real.exp D by ring,
      Real.log_div (div_pos hz hy).ne' he.ne', Real.log_exp]
  have hprod := mul_le_mul_of_nonneg_left (abs_sub_one_le_two_mul_abs_log hs hs₂) (abs_nonneg b)
  rw [hlog] at hprod
  calc
    _ = |(x / y - Real.exp D - b * (z / y)) / Real.exp D +
          b * (z / (Real.exp D * y) - 1)| := by congr 1; field_simp; ring
    _ ≤ _ := (abs_add_le ..).trans (by rw [abs_mul]; linarith only [hdiv, hprod])

/-- The order restriction absorbs the two terms in the earlier-rung correction. -/
theorem band_error_clock_le (d : ℕ) {p γ h : ℝ} (hp : 2 ≤ p) (hγ : 0 < γ) (hh : 1 ≤ h)
    (hr : p ^ 2 * γ * h ≤ 1) :
    p * Real.sqrt (γ / h) * (growthExponent d p * γ * h) ≤ p ^ 2 * γ ∧
    p * Real.sqrt (γ / h) * (p * Real.sqrt γ) ≤ p ^ 2 * γ := by
  have hp₀ : 0 ≤ p := by linarith
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hh₀ : 0 < h := by linarith
  have hs₁ : 1 ≤ Real.sqrt h := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hs := Real.sq_sqrt hh₀.le
  have hg := Real.sq_sqrt hγ.le
  have hsq : (p * Real.sqrt γ * Real.sqrt h) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, mul_pow, hs, hg, one_pow]
    exact hr
  have hpγh := le_of_sq_le_sq hsq (by norm_num)
  have hA : growthExponent d p ≤ p ^ 2 := by
    rw [growthExponent, div_le_iff₀ (by positivity)]
    have hpd : p + d ≤ p * (d + 2) := by
      nlinarith only [hp, mul_nonneg (sub_nonneg.mpr (show 1 ≤ p by linarith)) hd]
    have hmul := mul_le_mul_of_nonneg_left hpd hp₀
    nlinarith only [hmul, mul_nonneg (sq_nonneg p) (show 0 ≤ (d : ℝ) + 2 by positivity)]
  have hre : Real.sqrt (γ / h) * h = Real.sqrt γ * Real.sqrt h := by
    rw [Real.sqrt_div hγ.le, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [mul_assoc, ← sq, hs]
  constructor
  · calc
      _ = p * (growthExponent d p * γ) * (Real.sqrt (γ / h) * h) := by ring
      _ = growthExponent d p * γ * (p * Real.sqrt γ * Real.sqrt h) := by rw [hre]; ring
      _ ≤ growthExponent d p * γ * 1 := mul_le_mul_of_nonneg_left hpγh (by
        unfold growthExponent
        positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hA hγ.le
  · rw [Real.sqrt_div hγ.le]
    calc
      _ = p ^ 2 * (Real.sqrt γ) ^ 2 / Real.sqrt h := by ring
      _ = p ^ 2 * γ / Real.sqrt h := by rw [hg]
      _ ≤ _ := div_le_self (by positivity) hs₁

private theorem abs_log_sub_sub_one_le {s : ℝ} (hs : |s - 1| ≤ 1 / 2) :
    |Real.log s - (s - 1)| ≤ 2 * |s - 1| ^ 2 := by
  let t := -(s - 1)
  have ht : |t| ≤ 1 / 2 := by simpa only [t, abs_neg] using hs
  have h := Real.abs_log_sub_add_sum_range_le (show |t| < 1 by linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  have he : t + Real.log (1 - t) = Real.log s - (s - 1) := by
    have hs' : 1 - t = s := by dsimp [t]; ring
    rw [hs']
    dsimp [t]
    ring
  rw [he, show (1 + 1 : ℕ) = 2 from rfl] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - |t|)]
  rw [show |t| = |s - 1| by simp only [t, abs_neg]]
  nlinarith only [mul_nonneg (sq_nonneg |s - 1|) (show 0 ≤ 1 - 2 * |s - 1| by linarith)]

/-- A relative estimate on the normalized moment yields positivity, finiteness
and the signed logarithmic estimate. -/
theorem log_ratio_error_le {x : ℝ≥0∞} {y D b E ε : ℝ} (hy : 0 < y)
    (hs : |x.toReal / (Real.exp D * y) - 1| ≤ ε) (hsmall : ε ≤ 1 / 2)
    (h : |x.toReal / (Real.exp D * y) - 1 - b| ≤ E) :
    0 < x ∧ x < ⊤ ∧ |Real.log (x.toReal / y) - D - b| ≤ E + 2 * ε ^ 2 := by
  let s := x.toReal / (Real.exp D * y)
  have hdiv : 0 < Real.exp D * y := mul_pos (Real.exp_pos _) hy
  have hs₀ : 0 < s := by linarith only [(abs_le.mp (hs.trans hsmall)).1]
  have hx : 0 < x.toReal := by
    exact (div_pos_iff_of_pos_right hdiv).mp hs₀
  obtain ⟨hx₀, hxfin⟩ := ENNReal.toReal_pos_iff.mp hx
  have hlog : Real.log (x.toReal / y) - D = Real.log s := by
    dsimp only [s]
    rw [show x.toReal / (Real.exp D * y) = (x.toReal / y) / Real.exp D by ring,
      Real.log_div (div_pos hx hy).ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨hx₀, hxfin, ?_⟩
  rw [hlog]
  have hre := abs_log_sub_sub_one_le (hs.trans hsmall)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  calc
    _ = |Real.log s - (s - 1) + (s - 1 - b)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (by linarith only [hre, hsq, h])

end AZCondensed.Induction
