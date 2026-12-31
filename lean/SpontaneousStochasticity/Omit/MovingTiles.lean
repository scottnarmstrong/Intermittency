module

public import SpontaneousStochasticity.Omit.MovingAverageOscillation
public import Homogenization.Geometry.TriadicPartition
public import Homogenization.Besov.Basic
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.CoarseGraining.Subadditivity

/-! # The finite averaging of the moving-window errors -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support

/-- Descendant tiles have the physical center and side of the open-cube
carrier used by the moving average. -/
theorem omission_openCube_of_triadic {d : ℕ} (R : TriadicCube d) :
    openCubeSet R = openCube (cubeCenter R) ((3 : ℝ) ^ R.scale) := by
  ext x
  change (∀ i, ((R.index i : ℝ) - 1 / 2) * (3 : ℝ) ^ R.scale < x i ∧
    x i < ((R.index i : ℝ) + 1 / 2) * (3 : ℝ) ^ R.scale) ↔ _
  constructor
  · intro hx i _
    have hi := hx i
    change (R.index i : ℝ) * (3 : ℝ) ^ R.scale - (3 : ℝ) ^ R.scale / 2 < x i ∧
      x i < (R.index i : ℝ) * (3 : ℝ) ^ R.scale + (3 : ℝ) ^ R.scale / 2
    rw [sub_mul, add_mul, one_div, inv_mul_eq_div] at hi
    exact hi
  · intro hx i
    have hi := hx i (Set.mem_univ _)
    change (R.index i : ℝ) * (3 : ℝ) ^ R.scale - (3 : ℝ) ^ R.scale / 2 < x i ∧
      x i < (R.index i : ℝ) * (3 : ℝ) ^ R.scale + (3 : ℝ) ^ R.scale / 2 at hi
    rw [sub_mul, add_mul, one_div, inv_mul_eq_div]
    exact hi

/-- A triple tile of one or more levels below the outer cube fits in the
threefold enlarged outer cube, including at the boundary tiles. -/
theorem omission_moving_tile_padding {d : ℕ} (j : ℤ) {k : ℕ} (hk : 0 < k)
    {R : TriadicCube d} (hR : R ∈ descendantsAtDepth (originCube d j) k) :
    openCube (cubeCenter R) ((3 : ℝ) ^ (R.scale + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (j + 1)) := by
  have hscale : R.scale = j - (k : ℤ) := scale_eq_sub_of_mem_descendantsAtDepth hR
  have hb : (3 : ℝ) ^ (R.scale + 1) ≤ (3 : ℝ) ^ j :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hc : cubeCenter R ∈ openCube (0 : Vec d) ((3 : ℝ) ^ j) := by
    have hcenter : cubeCenter R ∈ openCubeSet R := by
      rw [omission_openCube_of_triadic, Classical.openCube_eq_supBall _ (by positivity)]
      exact Metric.mem_ball_self (by positivity)
    have h := openCubeSet_subset_of_mem_descendantsAtDepth hR hcenter
    rwa [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
  have hnext : (3 : ℝ) ^ (j + 1) = ((3 : ℝ) ^ j) * 3 := by
    rw [zpow_add₀ (by norm_num), zpow_one]
  intro x hx i hi
  have hxc := hx i hi
  have hci := hc i hi
  change cubeCenter R i - (3 : ℝ) ^ (R.scale + 1) / 2 < x i ∧
    x i < cubeCenter R i + (3 : ℝ) ^ (R.scale + 1) / 2 at hxc
  change 0 - (3 : ℝ) ^ j / 2 < cubeCenter R i ∧ cubeCenter R i < 0 + (3 : ℝ) ^ j / 2 at hci
  change 0 - (3 : ℝ) ^ (j + 1) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (j + 1) / 2
  rw [hnext]
  have hp : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
  exact ⟨by linarith only [hxc.1, hci.1, hb, hp], by linarith only [hxc.2, hci.2, hb, hp]⟩

/-- Jensen on each moving box and normalized averaging over the
descendant tiles give the global deterministic squared error. -/
theorem omission_moving_tiles_square {d : ℕ} (j : ℤ) (k : ℕ)
    (u : Vec d → ℝ) (hu : Measurable u) :
    let Q := originCube d j
    let s := (3 : ℝ) ^ (j - (k : ℤ))
    let g (x : Vec d) := (u x - volumeAverage (openCube x s) u) ^ 2
    let Z (R : TriadicCube d) := openCube (cubeCenter R) (3 * s)
    IntegrableOn g (openCubeSet Q) →
    (∀ R ∈ descendantsAtDepth Q k,
      MemLp (fun x => u x - volumeAverage (Z R) u) 2 (volume.restrict (Z R))) →
    volumeAverage (openCubeSet Q) g ≤
      (4 * (3 : ℝ) ^ d) * descendantsAverage Q k
        (fun R => volumeAverage (Z R) (fun x => (u x - volumeAverage (Z R) u) ^ 2)) := by
  intro Q s g Z hg hU
  have havg (R : TriadicCube d) : volumeAverage (openCubeSet R) g = cubeAverage R g := by
    rw [volumeAverage, volume_openCubeSet_toReal, ← setIntegral_cubeSet_eq_setIntegral_openCubeSet]
    rfl
  rw [havg Q, cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q k g
    ((integrableOn_cubeSet_iff_integrableOn_openCubeSet).2 hg)]
  unfold descendantsAverage
  rw [mul_left_comm (4 * (3 : ℝ) ^ d)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro R hR
  rw [← havg, omission_openCube_of_triadic, scale_eq_sub_of_mem_descendantsAtDepth hR]
  exact (omission_moving_average_oscillation (cubeCenter R) (by dsimp [s]; positivity) u hu
    (volumeAverage (Z R) u) (hU R hR)).2

end SpontaneousStochasticity.Omit
