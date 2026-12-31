module

public import AnomalousScaling.Ext.Increment.PointValues
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Prelim.Defs.Seminorms

/-!
# Interior cubes for increments

The two endpoints in AZ, Section 14, line 169 lie far enough from the parent boundary to use all
smaller centered cubes.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- A subcube of scale at most one below the parent fits around an interior center. -/
theorem inc_cube_subset {x y : Vec d} {m i : ℤ}
    (hy : y ∈ cube x (m - 1)) (hi : i ≤ m - 1) : cube y i ⊆ cube x m := by
  rw [Block.blk_cube_eq_ball, Block.blk_cube_eq_ball]
  rw [Block.blk_cube_eq_ball, Metric.mem_ball] at hy
  intro w hw
  rw [Metric.mem_ball] at hw ⊢
  have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hi
  have he : (3 : ℝ) ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [show m = 1 + (m - 1) by omega]
    rw [zpow_add₀ three_ne_zero, zpow_one]
  rw [he]
  have h0 : (0 : ℝ) ≤ 3 ^ (m - 1) := by positivity
  linarith only [dist_triangle w y x, hw, hy, h, h0]

/-- The cell and the two increment endpoints are in the inner cube of scale
one below the parent. The endpoint cubes of scale one below the cell lie
in the cube of scale one above the cell. -/
theorem inc_endpoints_subcubes {n m : ℤ} (hm : n + 2 ≤ m)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (m - 2))
    (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1) :
    let x := latticePt n z
    let y := latticePt n z'
    let a := y + (3 : ℝ) ^ n • ϑ.1
    let b := a + r • e'
    y ∈ cube x (m - 1) ∧ a ∈ cube x (m - 1) ∧ b ∈ cube x (m - 1) ∧
      cube a (n - 1) ⊆ cube y (n + 1) ∧ cube b (n - 1) ⊆ cube y (n + 1) := by
  intro x y a b
  have hsub : y - x = latticePt n (z' - z) := by
    ext k
    simp only [x, y, latticePt, Pi.smul_apply, Pi.sub_apply, Int.cast_sub, smul_eq_mul, mul_sub]
  have hy : dist y x < (3 : ℝ) ^ (m - 2) / 2 := by
    have hz' : latticePt n (z' - z) ∈ cube (0 : Vec d) (m - 2) := by
      rw [cube, zero_vadd]
      exact hz
    rw [Block.blk_cube_eq_ball, ← hsub, Metric.mem_ball, dist_zero_right] at hz'
    simpa only [dist_eq_norm] using hz'
  have hϑ : ‖ϑ.1‖ < (1 : ℝ) / 2 := by
    have h : cube (0 : Vec d) 0 = Metric.ball 0 (1 / 2) := by
      rw [Block.blk_cube_eq_ball, zpow_zero]
    exact mem_ball_zero_iff.1 (h ▸ ϑ.2)
  have ha : dist a y < (3 : ℝ) ^ n / 2 := by
    rw [dist_eq_norm, show a - y = (3 : ℝ) ^ n • ϑ.1 by dsimp [a]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_lt_mul_of_pos_left hϑ (by positivity)).trans_eq (by ring)
  have he : ‖e'‖ ≤ 1 := (norm_le_vecNorm e').trans_eq he'
  have hr0 : 0 < r := (zpow_pos three_pos _).trans hr.1
  have hb : dist b a ≤ (3 : ℝ) ^ (n - 1) := by
    rw [dist_eq_norm, show b - a = r • e' by dsimp [b]; abel, norm_smul,
      Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le he).trans hr.2
  have hn : (3 : ℝ) ^ n = 3 * 3 ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) by omega]
    rw [zpow_add₀ three_ne_zero, zpow_one]
  have hm' : (3 : ℝ) ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, zpow_add_one₀ three_ne_zero, mul_comm]
  have hn' : (3 : ℝ) ^ (n + 1) = 3 * 3 ^ n := by
    rw [zpow_add_one₀ three_ne_zero, mul_comm]
  have hnm : (3 : ℝ) ^ n ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hn0 : (0 : ℝ) < 3 ^ (n - 1) := by positivity
  have hby := dist_triangle b a y
  simp only [Block.blk_cube_eq_ball, Metric.mem_ball]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hy, hm', hnm, hn, hn0]
  · linarith only [dist_triangle a y x, ha, hy, hm', hnm, hn, hn0]
  · linarith only [dist_triangle b y x, hby, ha, hb, hy, hm', hnm, hn, hn0]
  · intro w hw
    rw [Metric.mem_ball] at hw ⊢
    linarith only [dist_triangle w a y, hw, ha, hn', hn, hn0]
  · intro w hw
    rw [Metric.mem_ball] at hw ⊢
    linarith only [dist_triangle w b y, hw, hby, ha, hb, hn', hn, hn0]

end AnomalousScaling
