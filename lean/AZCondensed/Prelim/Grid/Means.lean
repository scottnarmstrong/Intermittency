module

public import AZCondensed.Prelim.Cubes.Volume
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Mean comparison at the distance scale -/

public section

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem grid_midpoint_dist (a b : Vec d) :
    ‖midpoint ℝ a b - a‖ = ‖a - b‖ / 2 := by
  have h := dist_midpoint_left (𝕜 := ℝ) a b
  rw [dist_eq_norm, dist_eq_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [h, div_eq_inv_mul]

private theorem grid_centre_norm {x z : Vec d} {K : ℤ} (hx : x ∈ cube z K) :
    ‖x - z‖ ≤ (3 : ℝ) ^ K / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hj := mem_cube_iff_coord.1 hx j
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  linarith only [hj]

/-- Equation (5.6). The difference of the means over overlapping cubes is controlled by their scaled
oscillations. Only square integrability on the parent is needed. -/
theorem exists_mean_comparison_midpoint :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z x y : Vec d) (K i r : ℤ) (u : Vec d → ℝ),
        MemLp u 2 (volume.restrict (cube z (K + 1))) →
        x ∈ cube z K → y ∈ cube z K → i ≤ K →
        0 < ‖x - y‖ → ‖x - y‖ ≤ (3 : ℝ) ^ i → r ≤ i →
        (3 : ℝ) ^ (r - 1) < ‖x - y‖ → ‖x - y‖ ≤ (3 : ℝ) ^ r →
        ∀ v ∈ ({x, y} : Set (Vec d)),
          let w := midpoint ℝ x y
          |volumeAverage (cube v r) u - volumeAverage (cube w r) u| ≤
            C * (3 : ℝ) ^ r * (oscillationScaled r (cube v r) u +
              oscillationScaled r (cube w r) u) := by
  refine ⟨(3 : ℝ) ^ ((d : ℝ) / 2), by positivity, ?_⟩
  intro z x y K i r u hu hx hy hi _ _ hr _ hd v hv
  let w := midpoint ℝ x y
  let c := midpoint ℝ v w
  have hxz := grid_centre_norm hx
  have hyz := grid_centre_norm hy
  have hwz : ‖w - z‖ ≤ (3 : ℝ) ^ K / 2 := by
    have h := dist_midpoint_midpoint_le x y z z
    rw [midpoint_self, dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
    linarith only [h, hxz, hyz]
  have hvz : ‖v - z‖ ≤ (3 : ℝ) ^ K / 2 := by
    rcases Set.mem_insert_iff.1 hv with rfl | hv
    · exact hxz
    · rcases Set.mem_singleton_iff.1 hv with rfl
      exact hyz
  have hvw : ‖v - w‖ ≤ (3 : ℝ) ^ r / 2 := by
    rcases Set.mem_insert_iff.1 hv with rfl | hv
    · rw [norm_sub_rev, grid_midpoint_dist]
      linarith only [hd]
    · have hve := Set.mem_singleton_iff.1 hv
      subst v
      rw [norm_sub_rev, show w = midpoint ℝ y x by exact midpoint_comm x y,
        grid_midpoint_dist, norm_sub_rev y x]
      linarith only [hd]
  have hparent (a : Vec d) (ha : ‖a - z‖ ≤ (3 : ℝ) ^ K / 2) :
      cube a r ⊆ cube z (K + 1) := by
    rw [cube_subset_cube_iff (show r ≤ K + 1 by omega), zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    have hp : (3 : ℝ) ^ r ≤ (3 : ℝ) ^ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    linarith only [ha, hp, hpos]
  have hpow : (3 : ℝ) ^ r = (3 : ℝ) ^ (r - 1) * 3 := by
    rw [← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
  have hcv : cube c (r - 1) ⊆ cube v r := by
    rw [cube_subset_cube_iff (show r - 1 ≤ r by omega)]
    change 2 * ‖midpoint ℝ v w - v‖ ≤ _
    rw [grid_midpoint_dist]
    have hp : (0 : ℝ) < (3 : ℝ) ^ (r - 1) := by positivity
    linarith only [hvw, hpow, hp]
  have hcw : cube c (r - 1) ⊆ cube w r := by
    rw [cube_subset_cube_iff (show r - 1 ≤ r by omega)]
    change 2 * ‖midpoint ℝ v w - w‖ ≤ _
    rw [midpoint_comm (R := ℝ) v w, grid_midpoint_dist, norm_sub_rev w v]
    have hp : (0 : ℝ) < (3 : ℝ) ^ (r - 1) := by positivity
    linarith only [hvw, hpow, hp]
  have hmean (a : Vec d) (ha : ‖a - z‖ ≤ (3 : ℝ) ^ K / 2)
      (hs : cube c (r - 1) ⊆ cube a r) :
      |volumeAverage (cube c (r - 1)) u - volumeAverage (cube a r) u| ≤
        (3 : ℝ) ^ ((d : ℝ) / 2) * (3 : ℝ) ^ r * oscillationScaled r (cube a r) u := by
    have h := (cube_local_volume_comparison a c r (r - 1) hs u
      (hu.mono_measure (Measure.restrict_mono (hparent a ha) le_rfl))).2.2
    rw [Int.cast_sub, Int.cast_one, show (r : ℝ) - ((r : ℝ) - 1) = 1 by ring, mul_one] at h
    exact h
  change |volumeAverage (cube v r) u - volumeAverage (cube w r) u| ≤ _
  calc
    _ ≤ |volumeAverage (cube c (r - 1)) u - volumeAverage (cube v r) u| +
        |volumeAverage (cube c (r - 1)) u - volumeAverage (cube w r) u| := by
      rw [abs_sub_comm (volumeAverage (cube c (r - 1)) u) (volumeAverage (cube v r) u)]
      exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (hmean v hvz hcv) (hmean w hwz hcw)

end AZCondensed.Prelim
