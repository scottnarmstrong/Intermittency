module

public import AZCondensed.Frozen.Defs.Observation
public import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-! # Interior geometry of cell and increment observations. -/

public section

open Homogenization
open scoped Pointwise

namespace AZCondensed.Model

private theorem mem_observationWindow {d : ℕ} (y x : Vec d) (n : ℤ) :
    x ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) ↔
      ∀ i, |x i - y i| ≤ 5 / 6 * (3 : ℝ) ^ n := by
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

private theorem abs_coord_le_one {d : ℕ} {e : Vec d}
    (he : Book.Ch02.vecNorm e = 1) (i : Fin d) : |e i| ≤ 1 := by
  have h := sq_apply_le_vecNormSq e i
  rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he, one_pow] at h
  exact abs_le.2 ⟨by nlinarith only [h], by nlinarith only [h]⟩

/-- Lemma 3.5 (interior geometry). The observation window is inside the next smaller cube and
contains the faces and both endpoints. -/
theorem observationWindow_geometry {d : ℕ} (n m : ℤ) (z y e' υ : Vec d) (r : ℝ)
    (hm : n + 2 ≤ m)
    (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (he : Book.Ch02.vecNorm e' = 1)
    (hr : (3 : ℝ) ^ (n - 2) < r) (hr' : r ≤ (3 : ℝ) ^ (n - 1))
    (hυ : υ ∈ cube 0 0) :
    Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) ⊆ cube z (m - 1) ∧
      frontier (cube y n) ⊆ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) ∧
      y + (3 : ℝ) ^ n • υ ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) ∧
      y + (3 : ℝ) ^ n • υ + r • e' ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) := by
  have hn : (0 : ℝ) < 3 ^ n := by positivity
  have hm' : (0 : ℝ) < 3 ^ (m - 2) := by positivity
  have hnm : (3 : ℝ) ^ n ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : (3 : ℝ) ^ (m - 1) = 3 ^ (m - 2) * 3 := by
    rw [show m - 1 = m - 2 + 1 by omega, zpow_add_one₀ (by norm_num)]
  have hr0 : 0 < r := (zpow_pos (by norm_num) _).trans hr
  have hnr : (3 : ℝ) ^ (n - 1) = 3 ^ n / 3 := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
  rw [hnr] at hr'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Prelim.mem_cube_iff_coord]
    intro i
    calc
      |x i - z i| = |(x i - y i) + (y i - z i)| := by congr 1; ring
      _ ≤ |x i - y i| + |y i - z i| := abs_add_le _ _
      _ < (1 / 2) * (3 : ℝ) ^ (m - 1) := by
        rw [h3]
        exact lt_of_le_of_lt (add_le_add ((mem_observationWindow y x n).1 hx i) (Prelim.mem_cube_iff_coord.1 hyz i).le)
          (by linarith only [hnm, hm'])
  · refine frontier_subset_closure.trans (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall)
    exact (mem_observationWindow y x n).2 fun i ↦
      (Prelim.mem_cube_iff_coord.1 hx i).le.trans (by linarith only [hn])
  · apply (mem_observationWindow _ _ _).2
    intro i
    have hi := Prelim.mem_cube_iff_coord.1 hυ i
    simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hi
    change |y i + 3 ^ n * υ i - y i| ≤ _
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hn]
    nlinarith only [mul_le_mul_of_nonneg_left hi.le hn.le, hn]
  · apply (mem_observationWindow _ _ _).2
    intro i
    have hi := Prelim.mem_cube_iff_coord.1 hυ i
    simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hi
    change |y i + 3 ^ n * υ i + r * e' i - y i| ≤ _
    rw [show y i + 3 ^ n * υ i + r * e' i - y i = 3 ^ n * υ i + r * e' i by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hn, abs_of_pos hr0]
    have h1 := mul_le_mul_of_nonneg_left hi.le hn.le
    have h2 := mul_le_mul_of_nonneg_left (abs_coord_le_one he i) hr0.le
    nlinarith only [h1, h2, hr', hn]

end AZCondensed.Model
