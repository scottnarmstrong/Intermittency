module

public import IntermittentField.Exponents.Oscillation.Sum.Pointwise
public import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Oscillation.Sum.Bridge

/-!
# Local oscillations in terms of face moments

The continuous projection inequality controls the oscillation by the first
powers of the depth moments. In a cube enlarged by a factor of three about a
fine-grid point, depth one is the first depth on the fine grid. The depth-zero
moment is then absorbed by the depth-one moment.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

/-- The normalized (L^2) oscillation of a translated cube is bounded by the
weighted (L^p) face moments starting at depth zero or one. -/
theorem incUpper_oscillation_le_faceMoment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Vec d → ℝ), Continuous u →
      ∀ (c : Vec d) (n : ℤ) (p : ℝ), 2 ≤ p → ∀ k : ℕ, k ≤ 1 →
        ENNReal.ofReal (normalizedL2On (cube c n) (fun x ↦ u x - volumeAverage (cube c n) u)) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ n) *
            ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ)) * exoscMoment u c n p (k + j) ^ (1 / p)) := by
  obtain ⟨C, hC, hP⟩ := exproj_poincare_cont d
  refine ⟨2 * C, by positivity, fun u hu c n p hp k hk ↦ ?_⟩
  let Q := originCube d n
  let g : Vec d → ℝ := fun x ↦ u (c + x)
  let A : ℕ → ℝ := fun j ↦ exoscMoment u c n p j ^ (1 / p)
  let B : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ)) * A j)
  have hL : normalizedL2On (cube c n) (fun x ↦ u x - volumeAverage (cube c n) u) =
      (cubeBesovDepthAverage Q 2 g 0) ^ (1 / 2 : ℝ) := by
    have hh := exosc_cubeOscillation_eq n c hu
    change (3 : ℝ) ^ (-n) * _ = (3 : ℝ) ^ (-n) * _ at hh
    exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num)) hh
  have hp0 : 0 < p := by linarith
  have hp_inv : 0 ≤ 1 / p := by positivity
  have hm0 (j : ℕ) : 0 ≤ exoscMoment u c n p j := by
    unfold exoscMoment
    exact descendantsAverage_nonneg _ _ _ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hterm (j : ℕ) : ENNReal.ofReal (cubeFaceDepthSeminorm Q g j) ≤ B j := by
    have hz : Real.rpow 3 (-(j : ℝ)) = (3 : ℝ) ^ (-(j : ℤ)) := by
      rw [Real.rpow_eq_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]
    simp only [B, A, cubeFaceDepthSeminorm, Q, g, cubeFaceGrad_translate, hz]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by norm_num) _))
    have hh := Real.rpow_le_rpow
      (Real.rpow_nonneg (Real.sqrt_nonneg _) p) (exosc_sqrt_moment_le u c n hp j) hp_inv
    rw [← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div, div_self hp0.ne', Real.rpow_one] at hh
    exact hh
  let S : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ)) * A (k + j))
  have hsum : ∑' j : ℕ, B j ≤ 2 * S := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simpa only [S, B, zero_add] using le_mul_of_one_le_left' (a := S) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    · rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := B) (k := 1), Finset.sum_range_one]
      have hB0 : B 0 ≤ (∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ)) * A (1 + j))) := by
        refine le_trans ?_ (ENNReal.le_tsum (a := 0))
        simp only [B, A, Nat.cast_zero, neg_zero, zpow_zero, one_mul, Nat.add_zero]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hm0 0)
          (exosc_moment_mono hu c n (by linarith) (by omega)) hp_inv)
      have ht : ∑' j : ℕ, B (j + 1) ≤
          ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ)) * A (1 + j)) := by
        refine ENNReal.tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal ?_
        rw [Nat.add_comm 1 j]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hm0 _) _)
        exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      calc
        _ ≤ _ + _ := add_le_add hB0 ht
        _ = _ := by rw [two_mul]
  rw [hL]
  have hBase := hP c n u hu 0
  change _ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ n) *
    ∑' j : ℕ, ENNReal.ofReal (cubeFaceDepthSeminorm Q g (0 + j)) at hBase
  simp only [zero_add] at hBase
  calc
    _ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ n) * ∑' j : ℕ, B j :=
      hBase.trans (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hterm))
    _ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ n) * (2 * S) := mul_le_mul' le_rfl hsum
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end IntermittentField
