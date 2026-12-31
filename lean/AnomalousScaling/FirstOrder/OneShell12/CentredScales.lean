module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # Summing the Besov scales in the centring estimate

The fine-scale geometric tail of AZ 13:304 and the coarse-scale sum of AZ 13:312.
-/

public section

namespace AnomalousScaling.FirstOrder

private noncomputable def scaleRatio : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ))

private theorem scaleRatio_nonneg : 0 ≤ scaleRatio :=
  Real.rpow_nonneg zero_le_three _

private theorem scaleRatio_lt_one : scaleRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem scaleRatio_pow (n : ℕ) :
    scaleRatio ^ n = (3 : ℝ) ^ (-(n : ℝ) / 2) := by
  rw [scaleRatio, ← Real.rpow_mul_natCast zero_le_three]
  congr 1
  ring

/-- At the depths corresponding to (l \le k+1), the Besov weights form a geometric tail. -/
theorem oneShell_small_scale_sum_le (t k : ℤ) :
    ∑' n : ℕ, (if t - (n : ℤ) ≤ k + 1 then (3 : ℝ) ^ (-(n : ℝ) / 2) else 0) ≤
      ((3 : ℝ) ^ (1 / 2 : ℝ) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) *
        (3 : ℝ) ^ (-max ((t : ℝ) - k) 0 / 2) := by
  let a := (t - (k + 1)).toNat
  have ha (n : ℕ) : t - (n : ℤ) ≤ k + 1 ↔ a ≤ n := by
    dsimp only [a]
    rw [Int.toNat_le]
    omega
  let f (n : ℕ) := if a ≤ n then scaleRatio ^ n else 0
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      (summable_geometric_of_lt_one scaleRatio_nonneg scaleRatio_lt_one)
    · dsimp only [f]
      split <;> positivity [scaleRatio_nonneg]
    · dsimp only [f]
      split
      · rfl
      · exact pow_nonneg scaleRatio_nonneg _
  have hprefix : ∑ n ∈ Finset.range a, f n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.1 hn))
  have hshift : (∑' n, f n) = scaleRatio ^ a * (1 - scaleRatio)⁻¹ := by
    rw [← hf.sum_add_tsum_nat_add a, hprefix, zero_add]
    simp only [f, Nat.le_add_left, ite_eq_left, pow_add, mul_comm _ (scaleRatio ^ a)]
    rw [tsum_mul_left, tsum_geometric_of_lt_one scaleRatio_nonneg scaleRatio_lt_one]
  simp_rw [ha, ← scaleRatio_pow]
  change ∑' n, f n ≤ _
  change ∑' n, f n ≤ ((3 : ℝ) ^ (1 / 2 : ℝ) * (1 - scaleRatio)⁻¹) * _
  rw [hshift, scaleRatio_pow, mul_right_comm, ← Real.rpow_add (three_pos : (0 : ℝ) < 3)]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) ?_
  · have hcast : (t : ℝ) - k - 1 ≤ a := by
      have hi : t - k - 1 ≤ (a : ℤ) := by dsimp only [a]; omega
      exact_mod_cast hi
    by_cases htk : (t : ℝ) - k ≤ 0
    · rw [max_eq_right htk]
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      linarith only [this]
    · rw [max_eq_left (le_of_not_ge htk)]
      linarith only [hcast]
  · exact inv_nonneg.2 (sub_nonneg.2 scaleRatio_lt_one.le)

/-- **AZ 13:312**. The averaging factor on the coarse scales beats the Besov discount. -/
theorem oneShell_large_scale_sum_le (d : ℕ) (hd : 1 ≤ d) (t k : ℤ) :
    ∑ l ∈ Finset.Ioc (k + 1) t,
      (3 : ℝ) ^ (-((t : ℝ) - l) / 2) * (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - k)) ≤
      (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (3 : ℝ) ^ (-max ((t : ℝ) - k) 0 / 2) := by
  by_cases htk : t ≤ k + 1
  · rw [Finset.Ioc_eq_empty (by omega : ¬ k + 1 < t), Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 scaleRatio_lt_one.le))
      (Real.rpow_nonneg zero_le_three _)
  have htk' : (0 : ℝ) ≤ (t : ℝ) - k := by exact_mod_cast sub_nonneg.mpr (show k ≤ t by omega)
  rw [max_eq_left htk']
  let I := Finset.Ioc (k + 1) t
  let f (l : ℤ) := (l - k).toNat
  have hle (l : ℤ) (hl : l ∈ I) : k ≤ l := by
    have := (Finset.mem_Ioc.1 hl).1
    omega
  have hf (l : ℤ) (hl : l ∈ I) : ((f l : ℕ) : ℤ) = l - k :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hle l hl))
  have hinj : Set.InjOn f (↑I : Set ℤ) := by
    intro l hl l' hl' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hf l hl, hf l' hl'] at he
    omega
  calc
    _ ≤ ∑ l ∈ I, scaleRatio ^ f l * (3 : ℝ) ^ (-((t : ℝ) - k) / 2) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hc : (f l : ℝ) = (l : ℝ) - k := by exact_mod_cast hf l hl
      have hlk : (0 : ℝ) ≤ (l : ℝ) - k := by exact_mod_cast sub_nonneg.mpr (hle l hl)
      rw [scaleRatio_pow, hc, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd') hlk]
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_image (g := f) (f := fun n ↦ scaleRatio ^ n)
        (fun _ hx _ hy ↦ hinj hx hy)]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg zero_le_three _)
      change _ ≤ (1 - scaleRatio)⁻¹
      rw [← tsum_geometric_of_lt_one scaleRatio_nonneg scaleRatio_lt_one]
      exact Summable.sum_le_tsum _ (fun n _ ↦ pow_nonneg scaleRatio_nonneg n)
        (summable_geometric_of_lt_one scaleRatio_nonneg scaleRatio_lt_one)

end AnomalousScaling.FirstOrder
