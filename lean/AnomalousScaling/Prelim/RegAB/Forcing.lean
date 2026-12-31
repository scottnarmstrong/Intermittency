module

public import AnomalousScaling.Prelim.RegAB.Size
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summing the localized forcing costs

The one Hölder term in the top normalized size controls the full sum of
lower-scale forcing costs. See AZ sections/05-preliminaries.tex:364.
-/

public section

open Homogenization
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

/-- The quarter-power weights used for the forcing sum have a bounded sum
over every interval of scales below the top one. -/
private theorem reg_geometric_scale_sum (n l : ℤ) :
    ∑ j ∈ Finset.Icc n l, (3 : ℝ) ^ (-(((l : ℝ) - j) / 4)) ≤
      (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
  let q := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have hq0 : 0 ≤ q := Real.rpow_nonneg three_pos.le _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let f (j : ℤ) := (l - j).toNat
  have hf : Set.InjOn f (↑(Finset.Icc n l) : Set ℤ) := by
    intro i hi j hj h
    have hi' := (Finset.mem_Icc.1 hi).2
    have hj' := (Finset.mem_Icc.1 hj).2
    change (l - i).toNat = (l - j).toNat at h
    omega
  calc
    _ = ∑ j ∈ Finset.Icc n l, q ^ f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_Icc.1 hj).2
      change _ = ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (l - j).toNat
      rw [← Real.rpow_mul_natCast three_pos.le, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      congr 1
      push_cast
      ring
    _ = ∑ i ∈ (Finset.Icc n l).image f, q ^ i := (Finset.sum_image hf).symm
    _ ≤ _ := by
      rw [← tsum_geometric_of_lt_one hq0 hq1]
      exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun i _ ↦ pow_nonneg hq0 i)

/-- The normalized Hölder forcing sizes on a path sum to at most a fixed
multiple of the top-cube forcing size. -/
theorem sum_sizeDelta_le_top_of_diffusivityRatio {σbar : ℤ → ℝ} (hσ : ∀ k, 0 < σbar k)
    {γ : ℝ} (hγ : γ ≤ 1 / 4) {n m l : ℤ} (hml : m ≤ l) {W : Set (Vec d)} (U : ℤ → Set (Vec d))
    (hsub : ∀ j ∈ Finset.Icc n m, U j ⊆ W)
    (hratio : ∀ j ∈ Finset.Icc n m, σbar l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - j)) * σbar j)
    (g : Vec d → Vec d) (hg : sizeDelta σbar l W g ≠ ∞) :
    (∀ j ∈ Finset.Icc n m, sizeDelta σbar j (U j) g ≠ ∞) ∧
    ∑ j ∈ Finset.Icc n m, (sizeDelta σbar j (U j) g).toReal ≤
      (2 / (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))) * (sizeDelta σbar l W g).toReal := by
  have h (j : ℤ) (hj : j ∈ Finset.Icc n m) :=
    sizeDelta_le_of_diffusivityRatio hσ (hsub j hj) (hratio j hj) g
  have hf : ∀ j ∈ Finset.Icc n m, sizeDelta σbar j (U j) g ≠ ∞ :=
    fun j hj ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg) (h j hj)
  refine ⟨hf, ?_⟩
  have hb (j : ℤ) (hj : j ∈ Finset.Icc n m) :
      (sizeDelta σbar j (U j) g).toReal ≤
        (3 : ℝ) ^ (-(((l : ℝ) - j) / 4)) * (2 * (sizeDelta σbar l W g).toReal) := by
    have hj' := (Finset.mem_Icc.1 hj).2
    have hdiff : 0 ≤ ((l : ℝ) - j) := sub_nonneg.2 (by exact_mod_cast hj'.trans hml)
    have hineq : -((1 / 2 - γ) * ((l : ℝ) - j)) ≤ -(((l : ℝ) - j) / 4) := by
      linarith only [mul_le_mul_of_nonneg_right hγ hdiff]
    have hjb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg) (h j hj)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hjb
    refine hjb.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hineq) (by norm_num))
      ENNReal.toReal_nonneg).trans_eq ?_)
    ring
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ j ∈ Finset.Icc n m, (3 : ℝ) ^ (-(((l : ℝ) - j) / 4)) ≤
      (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans hml⟩)
      (fun _ _ _ ↦ Real.rpow_nonneg three_pos.le _)).trans (reg_geometric_scale_sum n l)
  exact (mul_le_mul_of_nonneg_right hsum
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).trans_eq (by ring)

end AnomalousScaling.Prelim
