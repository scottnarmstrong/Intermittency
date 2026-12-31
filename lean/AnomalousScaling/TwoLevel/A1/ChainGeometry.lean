module

public import AnomalousScaling.TwoLevel.Defs.Admissible
import AnomalousScaling.TwoLevel.Dipole.Energy
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.B12.ConfigDipoles

/-!
# Geometry of the parent-to-child comparison

The child centre lies on both grids used by the affine window lemma.
Cubes with centre there coincide with the window intersections throughout
the chain, with the scale (m+1) intersection used for the parent.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

private theorem parentChain_lattice_of_le {a b : ℤ} (hab : a ≤ b) (j : Fin d → ℤ) :
    ∃ k : Fin d → ℤ, latticePt b j = latticePt a k := by
  refine ⟨fun i ↦ (3 : ℤ) ^ (b - a).toNat * j i, ?_⟩
  have he : (3 : ℝ) ^ a * (3 : ℝ) ^ (b - a).toNat = (3 : ℝ) ^ b := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      Int.toNat_of_nonneg (sub_nonneg.2 hab), add_sub_cancel]
  funext i
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    ← mul_assoc, he]

/-- At each cutoff grid of Step 1, the child centre is a grid point of the
parent. Intersecting at scale (m+1) recovers the whole parent cube. -/
theorem parentChain_config_geometry
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) {c' : ℤ} (hc' : c' ≤ L) :
    let b := latticePt n (0 : Fin d → ℤ)
    let y := latticePt n i.1.1
    (∃ j : Fin d → ℤ, y = latticePt (c' - 2) j) ∧ y ∈ cube b m ∧
      cube y (m - 1) ⊆ cube b m ∧ cube b m ⊆ cube y (m + 1) := by
  intro b y
  have hgrid : ∃ j : Fin d → ℤ, y = latticePt (L - 2) j :=
    (childWindow hs i).centre_mem
  obtain ⟨j, hj⟩ := hgrid
  obtain ⟨z, hz⟩ := parentChain_lattice_of_le (b := L - 2) (a := c' - 2) (by omega) j
  have hb : b = (0 : Vec d) := twoLevel_latticePt_zero n
  have hy : y ∈ openCubeSet (originCube d (m - 2)) := i.2.1.2
  rw [azDipole_originCube_eq_ball, Metric.mem_ball, dist_zero_right] at hy
  have h3 : 0 < (3 : ℝ) ^ m := by positivity
  have hminus : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ m / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hminus' : (3 : ℝ) ^ (m - 1) = (3 : ℝ) ^ m / 3 :=
    zpow_sub_one₀ (by norm_num) m
  have hplus : (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m * 3 :=
    zpow_add_one₀ (by norm_num) m
  refine ⟨⟨z, hj.trans hz⟩, ?_, ?_, ?_⟩
  · rw [show cube b m = Metric.ball b ((3 : ℝ) ^ m / 2) from azDipole_cube_eq_ball b m,
      hb, Metric.mem_ball, dist_zero_right]
    rw [hminus] at hy
    linarith
  · rw [show cube y (m - 1) = Metric.ball y ((3 : ℝ) ^ (m - 1) / 2) from azDipole_cube_eq_ball y _,
      show cube b m = Metric.ball b ((3 : ℝ) ^ m / 2) from azDipole_cube_eq_ball b m, hb]
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    rw [Metric.mem_ball, dist_zero_right]
    have ht := norm_add_le (p - y) y
    rw [sub_add_cancel] at ht
    rw [hminus] at hy
    rw [hminus'] at hp
    linarith only [h3, ht, hy, hp]
  · rw [show cube b m = Metric.ball b ((3 : ℝ) ^ m / 2) from azDipole_cube_eq_ball b m,
      show cube y (m + 1) = Metric.ball y ((3 : ℝ) ^ (m + 1) / 2) from azDipole_cube_eq_ball y _, hb]
    intro p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    rw [Metric.mem_ball, dist_eq_norm, hplus]
    have ht := norm_sub_le p y
    rw [hminus] at hy
    linarith only [h3, ht, hy, hp]

end AnomalousScaling.TwoLevel
