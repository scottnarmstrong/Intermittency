module

public import AZCondensed.Prelim.Cubes.Geometry
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
import Algsuperdiff.Section4.Provider.Annular.LatticeCover

/-! # Grid centres and interior containment

The lattice tiling and containment are supplied by ABK's library. -/

public section

open Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped Pointwise

namespace AZCondensed.Prelim

variable {d : ℕ}

/-- A lattice centre has at least a half-cell margin inside the parent. -/
theorem latticePoint_margin {k m : ℤ} (hkm : k ≤ m)
    {a : Fin d → ℤ} (ha : a ∈ cellIndex d k m) :
    2 * ‖triadicLatticePoint k a‖ ≤ (3 : ℝ) ^ m - (3 : ℝ) ^ k := by
  have hsub : cube (triadicLatticePoint k a) k ⊆ cube (0 : Vec d) m := by
    intro x hx
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem] at hx
    rw [cube, zero_vadd]
    have h := translate_openCubeSet_originCube_subset hkm
      (v := a) (show a ∈ latticeCubeSet d k m from ha) hx
    simpa only [vadd_eq_add, neg_add_cancel_comm] using h
  simpa only [sub_zero] using
    (cube_subset_cube_iff hkm (triadicLatticePoint k a) 0).1 hsub

/-- Proposition 5.1 (grid cover). Find a grid centre within half a cell of a point in the interior,
with the three nested cube inclusions. -/
theorem exists_grid_centre_cube_cover (z x : Vec d) {i K : ℤ}
    (hi : i ≤ K - 2) (hx : x ∈ cube z K) :
    ∃ a ∈ cellIndex d i K,
      let w := z + triadicLatticePoint i a
      ‖x - w‖ ≤ (3 : ℝ) ^ i / 2 ∧
        cube x i ⊆ cube w (i + 1) ∧ cube w (i + 1) ⊆ cube w K ∧
        cube w K ⊆ cube z (K + 1) := by
  have hx' : x - z ∈ openCubeSet (originCube d K) := by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem] at hx
    simpa only [vadd_eq_add, sub_eq_neg_add] using hx
  obtain ⟨a, ha, hc⟩ :=
    exists_mem_latticeCubeSet_sub_mem_cubeSet (by omega : i ≤ K) hx'
  let w := z + triadicLatticePoint i a
  have hd : ‖x - w‖ ≤ (3 : ℝ) ^ i / 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have hj := (mem_cubeSet_originCube_iff.1 hc) j
    change |x j - (z j + triadicLatticePoint i a j)| ≤ (3 : ℝ) ^ i / 2
    change -(1 / 2 : ℝ) * (3 : ℝ) ^ i ≤
      x j - z j - triadicLatticePoint i a j ∧
      x j - z j - triadicLatticePoint i a j < (1 / 2 : ℝ) * (3 : ℝ) ^ i at hj
    exact abs_le.2 ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have hws : 2 * ‖w - z‖ ≤ (3 : ℝ) ^ K - (3 : ℝ) ^ i := by
    simpa only [w, add_sub_cancel_left] using
      latticePoint_margin (show i ≤ K by omega) (show a ∈ cellIndex d i K from ha)
  refine ⟨a, ha, hd, ?_, ?_, ?_⟩
  · rw [cube_subset_cube_iff (show i ≤ i + 1 by omega) x w]
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    have hp : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
    linarith only [hd, hp]
  · rw [cube_subset_cube_iff (show i + 1 ≤ K by omega) w w, sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rw [cube_subset_cube_iff (show K ≤ K + 1 by omega) w z]
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    have hp : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    have hpi : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
    linarith only [hws, hp, hpi]

/-- Lemma 7.4 (interior geometry). The observation region `K_y` (the closed sup-norm ball of radius
`5·3^n/6`)
lies in the interior of the parent cube. -/
theorem observation_region_interior {n m : ℤ} (hnm : n + 2 ≤ m)
    {a : Fin d → ℤ} (ha : a ∈ cellIndex d n (m - 2)) {x : Vec d}
    (hx : x ∈ Metric.closedBall (triadicLatticePoint n a) (5 / 6 * (3 : ℝ) ^ n)) :
    ‖x‖ ≤ 5 / 6 * (3 : ℝ) ^ n + 1 / 2 * ((3 : ℝ) ^ (m - 2) - (3 : ℝ) ^ n) ∧
    5 / 6 * (3 : ℝ) ^ n + 1 / 2 * ((3 : ℝ) ^ (m - 2) - (3 : ℝ) ^ n) <
      (3 : ℝ) ^ (m - 2) ∧ x ∈ cube 0 (m - 1) := by
  have hy := latticePoint_margin (show n ≤ m - 2 by omega) ha
  have hdist : ‖x - triadicLatticePoint n a‖ ≤ 5 / 6 * (3 : ℝ) ^ n := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have htri := norm_add_le (x - triadicLatticePoint n a) (triadicLatticePoint n a)
  rw [sub_add_cancel] at htri
  have hbound : ‖x‖ ≤ 5 / 6 * (3 : ℝ) ^ n +
      1 / 2 * ((3 : ℝ) ^ (m - 2) - (3 : ℝ) ^ n) := by
    linarith only [hy, hdist, htri]
  have hpow : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp : (0 : ℝ) < (3 : ℝ) ^ (m - 2) := by positivity
  have hlt : 5 / 6 * (3 : ℝ) ^ n + 1 / 2 * ((3 : ℝ) ^ (m - 2) - (3 : ℝ) ^ n) <
      (3 : ℝ) ^ (m - 2) := by linarith only [hpow, hp]
  refine ⟨hbound, hlt, ?_⟩
  rw [mem_cube_iff_coord]
  intro j
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
  rw [Pi.zero_apply, sub_zero, show m - 1 = (m - 2) + 1 by omega,
    zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  linarith only [hj, hbound, hlt, hp]

end AZCondensed.Prelim
