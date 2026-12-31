module

public import SpontaneousStochasticity.LocalBlock.FinitePartition
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The fine windows meeting a child cell -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization

/-- The selected fine lattice indices whose fine cubes meet the given
cell. Its defining predicate is the one in sections/05-contraction.tex:475. -/
noncomputable def localBlock_fineNeighbors {d : ℕ} (m k : ℤ) (z : Vec d) :
    Finset (Fin d → ℤ) :=
  let b := (3 : ℝ) ^ (m - 1)
  let a := (3 : ℝ) ^ m
  let R := (3 : ℝ) ^ (m + k)
  let T := {l : Fin d → ℤ |
    (openCube (b • (fun i => (l i : ℝ))) a ∩ openCube z R).Nonempty}
  have h : T.Finite := by
    obtain ⟨S, hS⟩ := localBlock_finiteMeetingCenters z (b := b) (r := a) (R := R)
      (by dsimp [R]; positivity) (by dsimp [a]; positivity) (by dsimp [b]; positivity)
    have he : T = ↑S := Set.ext fun l => (hS l).symm
    rw [he]
    exact S.finite_toSet
  h.toFinset

/-- The selected fine lattice family has the exact meeting criterion. -/
theorem localBlock_mem_fineNeighbors {d : ℕ} (m k : ℤ) (z : Vec d) (l : Fin d → ℤ) :
    l ∈ localBlock_fineNeighbors m k z ↔
      (openCube ((3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)) ((3 : ℝ) ^ m) ∩
        openCube z ((3 : ℝ) ^ (m + k))).Nonempty := by
  unfold localBlock_fineNeighbors
  exact Set.Finite.mem_toFinset _

/-- The larger fine windows in the good ellipticity tests lie in the
child's raw parent window. -/
theorem localBlock_fineNeighbor_window_subset {d : ℕ} (m k : ℤ) (hk : 2 ≤ k)
    (z y : Vec d) (hmeet :
      (openCube y ((3 : ℝ) ^ m) ∩ openCube z ((3 : ℝ) ^ (m + k))).Nonempty) :
    openCube y ((3 : ℝ) ^ (m + 2)) ⊆ openCube z ((3 : ℝ) ^ (m + k + 2)) := by
  obtain ⟨x, hxy, hxz⟩ := hmeet
  intro w hw
  let a := (3 : ℝ) ^ m
  let R := (3 : ℝ) ^ (m + k)
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have he : 9 * a ≤ R := by
    rw [show R = a * (3 : ℝ) ^ k by dsimp [R, a]; rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)],
      mul_comm (9 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num] using
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk) ha.le
  have hy : (3 : ℝ) ^ (m + 2) = 9 * a := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    dsimp [a]
    norm_num
    ring
  have hz : (3 : ℝ) ^ (m + k + 2) = 9 * R := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    dsimp [R]
    norm_num
    ring
  rw [hy, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball] at hw
  rw [hz, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball]
  rw [Classical.openCube_eq_supBall _ ha, Metric.mem_ball] at hxy
  rw [Classical.openCube_eq_supBall _ hR, Metric.mem_ball] at hxz
  have ht := (dist_triangle w y z).trans (add_le_add_right (dist_triangle y x z) _)
  rw [dist_comm y x] at ht
  linarith only [ht, hw, hxy, hxz, he, hR]

end SpontaneousStochasticity.LocalBlock
