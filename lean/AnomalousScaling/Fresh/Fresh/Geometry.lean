module

public import AnomalousScaling.Frozen.Defs.sideCube
public import AnomalousScaling.Frozen.Defs.cube
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import AnomalousScaling.Prelim.CountGeo.Paths
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-!
# Geometry for the one-shell comparisons

The inner cube has a margin of at least `3^(l-1)`, and the modulus from
(e.fr.incr) at the scale of the averaging cube gives the first summand
of (e.fr.shellcov).
-/

public section

open Homogenization
open scoped Real

namespace AnomalousScaling.Fresh

/-- A Euclidean ball of radius `3^(l-1)` about an inner-cube point lies in the parent. -/
theorem euclideanBall_subset_cube_of_mem_inner {d : ℕ} {x y : Vec d} {l : ℤ}
    (hy : y ∈ cube x (l - 2)) : euclideanBall y ((3 : ℝ) ^ (l - 1)) ⊆ cube x l := by
  intro z hz
  have hr : 0 < (3 : ℝ) ^ (l - 2) := zpow_pos (by norm_num) _
  have h3 : (3 : ℝ) ^ (l - 1) = 3 * (3 : ℝ) ^ (l - 2) := by
    rw [← zpow_one_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have h9 : (3 : ℝ) ^ l = 9 * (3 : ℝ) ^ (l - 2) := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hdy := mem_cube_iff_norm_sub_lt.1 hy
  have hdz : ‖z - y‖ < (3 : ℝ) ^ (l - 1) := by
    refine (norm_le_euclideanNorm (z - y)).trans_lt ?_
    change euclideanDist z y < _
    apply (sq_lt_sq₀ (euclideanDist_nonneg _ _) (zpow_nonneg (by norm_num) _)).1
    exact (euclideanSqDist_eq_euclideanDist_sq z y) ▸ hz
  apply mem_cube_iff_norm_sub_lt.2
  rw [← sub_add_sub_cancel z y x]
  refine (norm_add_le ..).trans_lt ?_
  rw [h3] at hdz
  rw [h9]
  linarith only [hr, hdy, hdz]

private theorem modulus_le {t A : ℝ} (ht : 0 ≤ t) (hA : 0 < A) (hle : t ≤ A) :
    t * (1 + log⁺ t⁻¹) ≤ A * (2 + log⁺ A⁻¹) := by
  obtain rfl | ht := ht.eq_or_lt
  · simp only [zero_mul]
    exact mul_nonneg hA.le (add_nonneg (by norm_num) Real.posLog_nonneg)
  have he : t⁻¹ = A⁻¹ * (A / t) := by field_simp
  have h := Real.posLog_mul (x := A⁻¹) (y := A / t)
  rw [← he] at h
  have hlog := (Real.posLog_le_abs (A / t)).trans_eq (abs_of_pos (div_pos hA ht))
  have h' := mul_le_mul_of_nonneg_left (h.trans (add_le_add_right hlog _)) ht.le
  have hcancel : t * (A / t) = A := by field_simp
  have h'' := mul_le_mul_of_nonneg_right hle
    (show 0 ≤ 1 + log⁺ A⁻¹ from add_nonneg zero_le_one Real.posLog_nonneg)
  linarith only [h', hcancel, h'']

/-- The spatial modulus for two points at distance at most the diameter of
a cube of side `3^L`, one of which is the centre. -/
theorem shellModulus_sideCube_le {d : ℕ} (hd : 1 ≤ d) {x y : Vec d} {s : ℝ} {k L : ℤ}
    (hs : 0 < s) (hside : s ≤ (3 : ℝ) ^ L) (hk : L ≤ k) (hy : y ∈ sideCube x s) :
    let t := euclideanDist y x / (3 : ℝ) ^ k
    t * (1 + log⁺ t⁻¹) ≤ 2 * (d : ℝ) * (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (L - k) := by
  let t := euclideanDist y x / (3 : ℝ) ^ k
  let A := (d : ℝ) * (3 : ℝ) ^ (L - k)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 < A := by dsimp [A]; positivity
  have ht : 0 ≤ t := div_nonneg (euclideanDist_nonneg _ _) (zpow_nonneg (by norm_num) _)
  have hnorm : ‖y - x‖ ≤ s / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (Real.norm_eq_abs _).symm ▸ (hy i).le
  have htt : t ≤ A := by
    dsimp [t, A]
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (zpow_nonneg (by norm_num) _)
    change euclideanNorm (y - x) ≤ _
    exact (euclideanNorm_le_dimension_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (hnorm.trans (by linarith only [hs, hside])) (by positivity))
  have hlog : log⁺ A⁻¹ ≤ ((k - L : ℤ) : ℝ) * Real.log 3 := by
    have hz : (3 : ℝ) ^ (L - k) ≤ A := le_mul_of_one_le_left (by positivity) hdR
    have hinv := inv_anti₀ (zpow_pos (by norm_num) (L - k)) hz
    rw [← zpow_neg, neg_sub] at hinv
    have hmono := Real.posLog_le_posLog (show -1 ≤ A⁻¹ by linarith only [inv_nonneg.mpr hA.le]) hinv
    have hpow : 1 ≤ (3 : ℝ) ^ (k - L) := one_le_zpow₀ (by norm_num) (sub_nonneg.mpr hk)
    have habs : 1 ≤ |(3 : ℝ) ^ (k - L)| := hpow.trans (le_abs_self _)
    rwa [Real.posLog_eq_log habs, Real.log_zpow] at hmono
  have hlog3 : Real.log 3 ≤ 2 := by linarith only [Real.log_three_lt_d9]
  have hdiff : 0 ≤ ((k - L : ℤ) : ℝ) := Int.cast_nonneg (sub_nonneg.mpr hk)
  change t * (1 + log⁺ t⁻¹) ≤ _
  refine (modulus_le ht hA htt).trans ?_
  calc
    _ ≤ A * (2 * (1 + ((k - L : ℤ) : ℝ))) := mul_le_mul_of_nonneg_left
      (by linarith only [hlog, mul_le_mul_of_nonneg_left hlog3 hdiff]) hA.le
    _ = _ := by dsimp [A]; ring

end AnomalousScaling.Fresh
