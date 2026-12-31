module

public import Homogenization.Sobolev.Fractional.ExactOverlapScalarComparison
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The 3/4 to 3/8 order change for the exact overlap seminorm -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory
open scoped ENNReal

private theorem energygood_three_rpow_neg_lt_one (s : ℝ) (hs : 0 < s) :
    (3 : ℝ≥0∞) ^ (-s) < 1 := by
  rw [← ENNReal.rpow_zero (x := (3 : ℝ≥0∞))]
  exact ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (neg_lt_zero.mpr hs)

private theorem energygood_overlap_depth_order {d : ℕ} (Q : TriadicCube d)
    (u : Vec d → ℝ) (hu : ExactOverlapIntegrable Q u) (j : ℕ) :
    exactOverlapDepthTerm Q (3 / 8) 2 u hu j =
      ((3 : ℝ≥0∞) ^ ((Q.scale : ℝ) * (3 / 8)) *
        ((3 : ℝ≥0∞) ^ (-(3 / 8 : ℝ))) ^ j) *
      exactOverlapDepthTerm Q (3 / 4) 2 u hu j := by
  unfold exactOverlapDepthTerm exactOverlapDepthWeight exactOverlapSourceDepth
  rw [Int.cast_sub, Int.cast_natCast, ← ENNReal.rpow_mul_natCast]
  simp only [← mul_assoc, ← ENNReal.rpow_add _ _ (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (by norm_num : (3 : ℝ≥0∞) ≠ ∞)]
  congr 2
  ring

/-- Summing the order gap converts the exact overlap depth supremum at
order 3/4 to the square-summed overlap seminorm at order 3/8. This is
the order change used with ABK (C.3) at sections/06-rate.tex:148. -/
theorem block_exactOverlap_scalar_order_change {d : ℕ} (Q : TriadicCube d)
    (u : Vec d → ℝ) (hu : ExactOverlapIntegrable Q u) :
    exactOverlapFiniteSeminorm (exactOverlapScalarTwoParameters ⟨3 / 8, by norm_num, by norm_num⟩)
        Q u hu ≤
      ((1 - (3 : ℝ≥0∞) ^ (-(3 / 4 : ℝ)))⁻¹) ^ ((2 : ℝ)⁻¹) *
        (3 : ℝ≥0∞) ^ ((Q.scale : ℝ) * (3 / 8)) *
        (⨆ j : ℕ, exactOverlapDepthTerm Q (3 / 4) 2 u hu j) := by
  let L := (3 : ℝ≥0∞) ^ ((Q.scale : ℝ) * (3 / 8))
  let q := (3 : ℝ≥0∞) ^ (-(3 / 8 : ℝ))
  let M := ⨆ j : ℕ, exactOverlapDepthTerm Q (3 / 4) 2 u hu j
  have hq : q ^ 2 = (3 : ℝ≥0∞) ^ (-(3 / 4 : ℝ)) := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hterm (j : ℕ) : exactOverlapDepthTerm Q (3 / 8) 2 u hu j ≤
      (L * M) * q ^ j := by
    rw [energygood_overlap_depth_order]
    calc
      _ ≤ (L * q ^ j) * M := mul_le_mul_right (le_iSup (fun j => exactOverlapDepthTerm Q (3 / 4) 2 u hu j) j) _
      _ = _ := mul_right_comm L _ _
  change (∑' j : ℕ, (exactOverlapDepthTerm Q (3 / 8) 2 u hu j) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) ≤ _
  calc
    _ ≤ (∑' j : ℕ, ((L * M) * q ^ j) ^ 2) ^ ((2 : ℝ)⁻¹) := by
      apply ENNReal.rpow_le_rpow ?_ (by norm_num)
      exact ENNReal.tsum_le_tsum fun j => by
        rw [ENNReal.rpow_two]
        exact pow_le_pow_left' (hterm j) 2
    _ = _ := by
      have hsum : (∑' j : ℕ, ((L * M) * q ^ j) ^ 2) =
          (L * M) ^ 2 * (1 - q ^ 2)⁻¹ := by
        simp_rw [mul_pow (L * M), ← pow_mul q, Nat.mul_comm _ 2, pow_mul q]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      rw [hsum, hq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two,
        ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)]
      exact (mul_comm (L * M) _).trans (mul_assoc _ L M).symm

/-- The order-change constant is finite. -/
theorem block_exactOverlap_order_change_constant_lt_top :
    ((1 - (3 : ℝ≥0∞) ^ (-(3 / 4 : ℝ)))⁻¹) ^ ((2 : ℝ)⁻¹) < ∞ := by
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  exact (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt
    (energygood_three_rpow_neg_lt_one (3 / 4) (by norm_num)))).ne

end SpontaneousStochasticity.Energygood
