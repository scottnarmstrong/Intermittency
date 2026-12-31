module

public import IntermittentField.Exponents.Dimension.Grid
import AnomalousScaling.Block.Defect12.Indicator
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# The cells of `𝒞_{-N}(A_*)` and the half-open grid

`N = n + 2`, `ρ = 3^{-N}`: the open cells `x + □_{-N}` with centres `ρ z`, `z` in
`cellIndex d (-N) (-2)`, are the cells of `A_* = □_{-2}`; the half-open grid cells `hcell d n z`
meeting `A_*` are indexed by the same `z` (`sections/08-exponents.tex:314`).
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField.Dimension

variable {d : ℕ}

theorem cube_eq_ball (c : Vec d) (l : ℤ) : cube c l = Metric.ball c ((3 : ℝ) ^ l / 2) :=
  AnomalousScaling.Block.blk_cube_eq_ball c l

theorem closure_cube_eq (c : Vec d) (l : ℤ) :
    closure (cube c l) = Metric.closedBall c ((3 : ℝ) ^ l / 2) := by
  rw [cube_eq_ball, closure_ball _ (by positivity)]

theorem zpow_cell (n : ℕ) : (3 : ℝ) ^ (-((n : ℤ) + 2)) = ((3 : ℝ) ^ (n + 2))⁻¹ := by
  rw [zpow_neg, ← zpow_natCast]; push_cast; rfl

theorem latticePt_cell (n : ℕ) (z : Fin d → ℤ) :
    latticePt (-((n : ℤ) + 2)) z = fun i => ((3 : ℝ) ^ (n + 2))⁻¹ * z i := by
  funext i
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, zpow_cell]

theorem hcell_subset_closedBall (n : ℕ) (z : Fin d → ℤ) :
    hcell d n z ⊆ Metric.closedBall (latticePt (-((n : ℤ) + 2)) z)
      ((3 : ℝ) ^ (-((n : ℤ) + 2)) / 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, latticePt_cell, zpow_cell]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h := hx i (Set.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.sub_apply]
  constructor <;> nlinarith [h.1, h.2]

/-- `z` indexes a cell of `A_*` iff `|z_i| < 3^n / 2`. -/
theorem mem_cellIndex_iff (n : ℕ) (z : Fin d → ℤ) :
    z ∈ cellIndex d (-((n : ℤ) + 2)) (-2) ↔ ∀ i, |(z i : ℝ)| < (3 : ℝ) ^ n / 2 := by
  have ht : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have key : ∀ x : ℝ, ((-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-2 : ℤ) < ((3 : ℝ) ^ (n + 2))⁻¹ * x ∧
      ((3 : ℝ) ^ (n + 2))⁻¹ * x < (1 / 2 : ℝ) * (3 : ℝ) ^ (-2 : ℤ)) ↔ |x| < (3 : ℝ) ^ n / 2 := by
    intro x
    have e : ((3 : ℝ) ^ (n + 2))⁻¹ = (9 * (3 : ℝ) ^ n)⁻¹ := by rw [pow_add]; norm_num; ring
    rw [e, abs_lt, show (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 by norm_num, inv_mul_eq_div]
    rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  unfold cellIndex
  show _ ∈ openCubeSet (originCube d (-2)) ↔ _
  rw [mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i => ?_
  rw [← key]
  simp only [Pi.smul_apply, smul_eq_mul, zpow_cell]

/-- The half-open grid cells which meet `A_*` are cells of `A_*`. -/
theorem mem_cellIndex_of_mem_hcell {n : ℕ} {z : Fin d → ℤ} {x : Vec d} (hx : x ∈ hcell d n z)
    (hxA : x ∈ cube 0 (-2)) : z ∈ cellIndex d (-((n : ℤ) + 2)) (-2) := by
  rw [mem_cellIndex_iff]
  obtain ⟨k, hk⟩ : Odd ((3 : ℤ) ^ n) := Odd.pow (by decide)
  have hk' : (3 : ℝ) ^ n = 2 * k + 1 := by exact_mod_cast hk
  have hxA' : ‖x - 0‖ < (3 : ℝ) ^ (-2 : ℤ) / 2 := mem_cube_iff_norm_sub_lt.1 hxA
  intro i
  have hxi : |x i| < 1 / 18 := by
    have := (norm_le_pi_norm (x - 0) i).trans_lt hxA'
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at this
    refine this.trans_le (le_of_eq ?_)
    norm_num
  rw [abs_lt] at hxi
  have hρ : ((3 : ℝ) ^ (n + 2))⁻¹ * (9 * (2 * k + 1)) = 1 := by
    have e : (3 : ℝ) ^ (n + 2) = 9 * (2 * k + 1) := by rw [pow_add, hk']; ring
    rw [e]
    exact inv_mul_cancel₀ (by rw [← hk']; positivity)
  have hρ0 : (0 : ℝ) < ((3 : ℝ) ^ (n + 2))⁻¹ := by positivity
  have h := hx i (Set.mem_univ i)
  have hz1 : (z i : ℝ) < k + 1 := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc (1 / 2)) hρ0.le
    nlinarith [h.1, hxi.2]
  have hz2 : -(k : ℝ) - 1 < z i := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left (add_le_add_left hc (1 / 2)) hρ0.le
    nlinarith [h.2, hxi.1]
  have hz1' : z i < k + 1 := by exact_mod_cast hz1
  have hz2' : -k - 1 < z i := by exact_mod_cast hz2
  rw [abs_lt, hk']
  constructor <;> [skip; skip] <;>
  · have a : (z i : ℝ) ≤ k := by exact_mod_cast (by lia : z i ≤ k)
    have b : -(k : ℝ) ≤ z i := by exact_mod_cast (by lia : -k ≤ z i)
    linarith

theorem latticePt_mem_cube_zero {n k : ℤ} {z : Fin d → ℤ} (hz : z ∈ cellIndex d n k) :
    latticePt n z ∈ cube 0 k := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd]
  exact hz

/-- The open cells of `A_*` lie in `closure □_0`, where `μ` lives. -/
theorem ball_cell_subset {n : ℕ} {z : Fin d → ℤ} (hz : z ∈ cellIndex d (-((n : ℤ) + 2)) (-2)) :
    Metric.ball (latticePt (-((n : ℤ) + 2)) z) ((3 : ℝ) ^ (-((n : ℤ) + 2)) / 2) ⊆
      closure (cube 0 0) := by
  rw [closure_cube_eq]
  intro y hy
  have h1 := mem_cube_iff_norm_sub_lt.1 (latticePt_mem_cube_zero hz)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have h2 : (3 : ℝ) ^ (-((n : ℤ) + 2)) ≤ 1 / 9 := by
    rw [zpow_cell, ← one_div, one_div_le_one_div (by positivity) (by norm_num)]
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by lia)
  have h3 : ‖y‖ ≤ ‖y - latticePt (-((n : ℤ) + 2)) z‖ + ‖latticePt (-((n : ℤ) + 2)) z‖ :=
    calc ‖y‖ = ‖(y - latticePt (-((n : ℤ) + 2)) z) + latticePt (-((n : ℤ) + 2)) z‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [sub_zero] at h1
  have h4 : (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 := by norm_num
  have h5 : (3 : ℝ) ^ (0 : ℤ) = 1 := by norm_num
  rw [h4] at h1
  rw [h5]
  linarith

theorem ball_zero_subset : Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2) ⊆ closure (cube 0 0) := by
  rw [closure_cube_eq]
  refine Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall ?_)
  norm_num

end IntermittentField.Dimension
