module

public import SpontaneousStochasticity.Perturb.Grid
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The translated grids and nested windows -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open SpontaneousStochasticity.Classical

variable {d : ℕ}

private theorem perturb_cube_sub_center_iff {x y z : Vec d} {r : ℝ} :
    x - z ∈ openCube y r ↔ x ∈ openCube (y + z) r := by
  constructor
  · intro h i hi
    have hh := h i hi
    change x i - z i ∈ Set.Ioo (y i - r / 2) (y i + r / 2) at hh
    change x i ∈ Set.Ioo (y i + z i - r / 2) (y i + z i + r / 2)
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  · intro h i hi
    have hh := h i hi
    change x i ∈ Set.Ioo (y i + z i - r / 2) (y i + z i + r / 2) at hh
    change x i - z i ∈ Set.Ioo (y i - r / 2) (y i + r / 2)
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

theorem perturb_cube_mono (z : Vec d) {r s : ℝ} (hrs : r ≤ s) :
    openCube z r ⊆ openCube z s := by
  intro x hx i hi
  have hh := hx i hi
  exact ⟨by linarith only [hh.1, hrs], by linarith only [hh.2, hrs]⟩

theorem perturb_cube_closure_subset (z : Vec d) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    closure (openCube z r) ⊆ openCube z s := by
  rw [closure_openCube_eq_supClosedBall _ hr, openCube_eq_supBall _ (hr.trans hrs)]
  exact Metric.closedBall_subset_ball (by linarith only [hrs])

theorem perturb_grid_window_subset_translate (m : ℤ) (k : ℕ) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hgap : (3 : ℝ) ^ (-(k : ℤ)) ≤ ρ' - ρ)
    {x y z : Vec d} (hx : x ∈ openCube z (ρ * (3 : ℝ) ^ (m + 2)))
    (hxy : dist x y ≤ (3 : ℝ) ^ (m - (k : ℤ) - 2)) :
    openCube y ((3 : ℝ) ^ (m - (k : ℤ))) ⊆ openCube z (ρ' * (3 : ℝ) ^ (m + 2)) := by
  have hx' : x - z ∈ openCube 0 (ρ * (3 : ℝ) ^ (m + 2)) :=
    perturb_cube_sub_center_iff.mpr (by simpa only [zero_add] using hx)
  have he : y - z + z = y := sub_add_cancel _ _
  have hxy' : dist (x - z) (y - z) ≤ (3 : ℝ) ^ (m - (k : ℤ) - 2) := by
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hxy
  have h := perturb_grid_window_subset m k hρ hgap hx' hxy'
  intro t ht
  have ht' : t - z ∈ openCube (y - z) ((3 : ℝ) ^ (m - (k : ℤ))) :=
    perturb_cube_sub_center_iff.mpr (by rwa [he])
  simpa only [zero_add] using (perturb_cube_sub_center_iff.mp (h ht'))

theorem perturb_grid_near_pair_translate (m : ℤ) (k : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 7 / 8) {x t z : Vec d}
    (hx : x ∈ openCube z (ρ * (3 : ℝ) ^ (m + 2)))
    (hxt : dist x t < (3 : ℝ) ^ (m - (k : ℤ) - 2)) :
    ∃ v ∈ perturbGrid d m k,
      let y := triadicLatticePoint (m - (k : ℤ) - 2) v + z
      dist x y ≤ (3 : ℝ) ^ (m - (k : ℤ) - 2) ∧
        x ∈ openCube y ((3 : ℝ) ^ (m - (k : ℤ) - 1)) ∧
        t ∈ openCube y ((3 : ℝ) ^ (m - (k : ℤ) - 1)) := by
  have hx' : x - z ∈ openCube 0 (ρ * (3 : ℝ) ^ (m + 2)) :=
    perturb_cube_sub_center_iff.mpr (by simpa only [zero_add] using hx)
  have hxt' : dist (x - z) (t - z) < (3 : ℝ) ^ (m - (k : ℤ) - 2) := by
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hxt
  obtain ⟨v, hv, hdist, hxv, htv⟩ := perturb_grid_near_pair m k hρ hρ₁ hx' hxt'
  refine ⟨v, hv, ?_, perturb_cube_sub_center_iff.mp hxv, perturb_cube_sub_center_iff.mp htv⟩
  have he : x - z - triadicLatticePoint (m - (k : ℤ) - 2) v =
      x - (triadicLatticePoint (m - (k : ℤ) - 2) v + z) := by abel
  rwa [dist_eq_norm, he, ← dist_eq_norm] at hdist

end SpontaneousStochasticity.Perturb
