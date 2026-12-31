module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import AnomalousScaling.Prelim.CountGeo.Summation

/-!
# Structure-function bounds for the increment rate

The exponent limit controls both the leading moment and the geometric
tail in the proof of Theorem 3.17(c), *The intermittent field*, 08-exponents.tex:385–426.
-/

public section

open Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- An exponent limit gives a lower power bound and bounds the
geometrically weighted sum of finer-scale order-(p) norms. The sequence
uses depth (N+2) at index (N). -/
theorem incrate_exponent_tail (S : ℕ → ℝ≥0∞) {p ξ α β : ℝ} (hp : 0 < p)
    (hα : α < ξ) (hβ : ξ < β) (hβp : β < p)
    (hS : ∀ N, 0 < S N ∧ S N < ⊤)
    (hξ : Tendsto (fun N : ℕ ↦ Real.logb 3 (S N).toReal / ((N : ℝ) + 2)) atTop (𝓝 ξ)) :
    ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ (α / p * ((N : ℝ) + 2))) ≤ S N ^ (1 / p) ∧
      (∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ))) * S (N + s) ^ (1 / p)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (β / p * ((N : ℝ) + 2)) * (1 - (3 : ℝ) ^ (β / p - 1))⁻¹) := by
  have hp₁ : 0 ≤ 1 / p := by positivity
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hb : (1 : ℝ) < 3 := by norm_num
  have hSpos (N : ℕ) : 0 < (S N).toReal := ENNReal.toReal_pos (hS N).1.ne' (hS N).2.ne
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hξ.eventually (gt_mem_nhds hβ))
  have hupper (N : ℕ) (hN : N₀ ≤ N) : S N ^ (1 / p) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (β / p * ((N : ℝ) + 2))) := by
    have H := (div_le_iff₀ (by positivity : 0 < (N : ℝ) + 2)).1 (hN₀ N hN).le
    have H' := (Real.logb_le_iff_le_rpow hb (hSpos N)).1 H
    have H'' := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal H') hp₁
    rw [ENNReal.ofReal_toReal (hS N).2.ne,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h3.le _) hp₁, ← Real.rpow_mul h3.le,
      show β * ((N : ℝ) + 2) * (1 / p) = β / p * ((N : ℝ) + 2) by ring] at H''
    exact H''
  filter_upwards [hξ.eventually (lt_mem_nhds hα), eventually_ge_atTop N₀] with N hN₁ hN₂
  constructor
  · have H := (le_div_iff₀ (by positivity : 0 < (N : ℝ) + 2)).1 hN₁.le
    have H' := (Real.le_logb_iff_rpow_le hb (hSpos N)).1 (show α * ((N : ℝ) + 2) ≤ _ from H)
    have H'' := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal H') hp₁
    rw [ENNReal.ofReal_toReal (hS N).2.ne,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h3.le _) hp₁, ← Real.rpow_mul h3.le,
      show α * ((N : ℝ) + 2) * (1 / p) = α / p * ((N : ℝ) + 2) by ring] at H''
    exact H''
  · have hq : (3 : ℝ) ^ (β / p - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hb (sub_neg.2 ((div_lt_one hp).2 hβp))
    refine AnomalousScaling.tsum_ofReal_geometric_le (Real.rpow_nonneg h3.le _)
      (Real.rpow_nonneg h3.le _) hq fun s ↦ ?_
    refine (mul_le_mul_right (hupper (N + s) (by omega)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (zpow_nonneg h3.le _), ← Real.rpow_intCast, Int.cast_neg,
      Int.cast_natCast, ← Real.rpow_add h3, ← Real.rpow_natCast, ← Real.rpow_mul h3.le,
      ← Real.rpow_add h3, Nat.cast_add]
    congr 2
    ring

end IntermittentField
