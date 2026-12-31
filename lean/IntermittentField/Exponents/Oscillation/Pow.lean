module

public import AnomalousScaling.Frozen.Defs.cellAvg
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# `|v|^p ≤ d^{p-1} ∑_a |v_a|^p` (08:178)
-/

public section

open Homogenization Homogenization.Book.Ch02 Finset

namespace IntermittentField

variable {d : ℕ}

/-- `|v|^p ≤ d^{p-1} ∑_a |v_a|^p` for `p ≥ 1`. -/
theorem exosc_vecNorm_rpow_le [NeZero d] (v : Vec d) {p : ℝ} (hp : 1 ≤ p) :
    vecNorm v ^ p ≤ (d : ℝ) ^ (p - 1) * ∑ a, |v a| ^ p := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hs : vecNorm v ≤ ∑ a, |v a| := by
    refine (pow_le_pow_iff_left₀ (vecNorm_nonneg _) (sum_nonneg fun i _ ↦ abs_nonneg _) two_ne_zero).1 ?_
    rw [vecNorm_sq_eq_vecNormSq]
    change ∑ i, v i * v i ≤ _
    simp only [← abs_mul_abs_self (v _), ← sq]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin d)) (fun _ ↦ 1 / (d : ℝ))
    (fun a ↦ |v a|) (fun _ _ ↦ by positivity) (by simp [Finset.sum_const])
    (fun _ _ ↦ abs_nonneg _) hp
  have h2 : (∑ a, |v a|) ^ p ≤ (d : ℝ) ^ (p - 1) * ∑ a, |v a| ^ p := by
    simp only [← Finset.mul_sum] at h1
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), one_div,
      Real.inv_rpow hd.le] at h1
    have hdp : (d : ℝ) ^ p = d * (d : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_one_add' hd.le (by linarith)]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d : ℝ) ^ p by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, hdp] at h3
    calc (∑ a, |v a|) ^ p ≤ d * (d : ℝ) ^ (p - 1) * ((d : ℝ)⁻¹ * ∑ a, |v a| ^ p) := h3
      _ = _ := by field_simp
  exact (Real.rpow_le_rpow (vecNorm_nonneg _) hs (by linarith)).trans h2

end IntermittentField
