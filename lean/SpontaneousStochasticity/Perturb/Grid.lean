module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import SpontaneousStochasticity.Ergodic.Triadic
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Algebra.Order.Round

/-! # The finite grids for the skew perturbation estimate -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization Set
open Algsuperdiff.Section4.Support (triadicLatticePoint latticeCubeSet)
open Algsuperdiff.Section4.Provider.Annular (latticeCubeFinset)
open SpontaneousStochasticity.Classical

/-- Integer labels for the points of spacing `3^(m-l-2)` in the outer cube. -/
@[expose] noncomputable def perturbGrid (d : ℕ) (m : ℤ) (l : ℕ) : Finset (Fin d → ℤ) :=
  latticeCubeFinset d (m - (l : ℤ) - 2) (m + 2)

/-- The finite grid has exactly the number of centers used in the tail bound. -/
theorem perturbGrid_card (d : ℕ) (m : ℤ) (l : ℕ) :
    (perturbGrid d m l).card = 3 ^ (d * (l + 4)) := by
  rw [perturbGrid, Algsuperdiff.Section4.Provider.Annular.latticeCubeFinset_card (by omega),
    ← pow_mul]
  congr 2
  omega

/-- The enumeration uses precisely the lattice points inside the open cube. -/
theorem mem_perturbGrid_iff {d : ℕ} {m : ℤ} {l : ℕ} {v : Fin d → ℤ} :
    v ∈ perturbGrid d m l ↔
      triadicLatticePoint (m - (l : ℤ) - 2) v ∈ openCube 0 ((3 : ℝ) ^ (m + 2)) := by
  rw [perturbGrid, Algsuperdiff.Section4.Provider.Annular.mem_latticeCubeFinset_iff (by omega)]
  change _ ∈ openCubeSet (originCube d (m + 2)) ↔ _
  rw [Ergodic.triadic_openCubeSet_eq_openCube, cubeScaleFactor_originCube]
  have hz : triadicCubeShift (originCube d (m + 2)) = 0 := by
    ext i
    simp [triadicCubeShift, originCube]
  rw [hz]

/-- Every local depth test takes place within the larger observation cube. -/
theorem perturbGrid_cube_subset {d : ℕ} {m : ℤ} {l : ℕ} {v : Fin d → ℤ}
    (hv : v ∈ perturbGrid d m l) :
    openCube (triadicLatticePoint (m - (l : ℤ) - 2) v) ((3 : ℝ) ^ (m - (l : ℤ))) ⊆
      openCube 0 ((3 : ℝ) ^ (m + 3)) := by
  have hc := mem_perturbGrid_iff.mp hv
  rw [openCube_eq_supBall _ (by positivity), Metric.mem_ball] at hc
  rw [openCube_eq_supBall _ (by positivity), openCube_eq_supBall _ (by positivity)]
  have hs : (3 : ℝ) ^ (m - (l : ℤ)) ≤ (3 : ℝ) ^ (m + 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have he : (3 : ℝ) ^ (m + 3) = (3 : ℝ) ^ (m + 2) * 3 := by
    rw [show m + 3 = m + 2 + 1 by omega, zpow_add_one₀ (by norm_num)]
  intro x hx
  rw [Metric.mem_ball] at hx ⊢
  linarith only [dist_triangle x (triadicLatticePoint (m - (l : ℤ) - 2) v) 0, hx, hc, hs, he,
    (show 0 < (3 : ℝ) ^ (m + 2) by positivity)]

private theorem perturb_parent_ratio (m : ℤ) (k : ℕ) :
    (3 : ℝ) ^ (-(k : ℤ)) * (3 : ℝ) ^ (m + 2) =
      81 * (3 : ℝ) ^ (m - (k : ℤ) - 2) := by
  rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
    show -(k : ℤ) + (m + 2) = m - (k : ℤ) - 2 + 4 by omega,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num
  ring

private theorem perturb_grid_side (j : ℤ) :
    (3 : ℝ) ^ j = 9 * (3 : ℝ) ^ (j - 2) := by
  rw [show j = j - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num
  ring

/-- A grid-scale cube centered within one mesh spacing of the inner
window fits in the larger window. -/
theorem perturb_grid_window_subset {d : ℕ} (m : ℤ) (k : ℕ) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hgap : (3 : ℝ) ^ (-(k : ℤ)) ≤ ρ' - ρ)
    {x y : Vec d} (hx : x ∈ openCube 0 (ρ * (3 : ℝ) ^ (m + 2)))
    (hxy : dist x y ≤ (3 : ℝ) ^ (m - (k : ℤ) - 2)) :
    openCube y ((3 : ℝ) ^ (m - (k : ℤ))) ⊆ openCube 0 (ρ' * (3 : ℝ) ^ (m + 2)) := by
  have hρ' : 0 < ρ' := by
    have hp : 0 < (3 : ℝ) ^ (-(k : ℤ)) := by positivity
    linarith only [hρ, hgap, hp]
  have hgap' := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ (3 : ℝ) ^ (m + 2) by positivity)
  rw [perturb_parent_ratio, sub_mul] at hgap'
  rw [openCube_eq_supBall _ (by positivity), Metric.mem_ball] at hx
  rw [openCube_eq_supBall _ (by positivity), openCube_eq_supBall _ (by positivity)]
  intro t ht
  rw [Metric.mem_ball, perturb_grid_side] at ht
  rw [Metric.mem_ball]
  linarith only [ht, hx, hxy, hgap', dist_triangle t y 0, dist_triangle y x 0,
    dist_comm y x, (show 0 < (3 : ℝ) ^ (m - (k : ℤ) - 2) by positivity)]

private theorem perturb_round_coord {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |t - a * (round (t / a) : ℤ)| ≤ a / 2 := by
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (t / a)) ha.le
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, mul_sub,
    mul_div_cancel₀ _ ha.ne', mul_one_div] at h
  exact h

/-- Points closer than one mesh spacing lie in a common middle-third cube.
Rounding their midpoint gives a center within one spacing of the first point. -/
theorem perturb_grid_near_pair {d : ℕ} (m : ℤ) (k : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 7 / 8) {x t : Vec d}
    (hx : x ∈ openCube 0 (ρ * (3 : ℝ) ^ (m + 2)))
    (hxt : dist x t < (3 : ℝ) ^ (m - (k : ℤ) - 2)) :
    ∃ v ∈ perturbGrid d m k,
      let y := triadicLatticePoint (m - (k : ℤ) - 2) v
      dist x y ≤ (3 : ℝ) ^ (m - (k : ℤ) - 2) ∧
        x ∈ openCube y ((3 : ℝ) ^ (m - (k : ℤ) - 1)) ∧
        t ∈ openCube y ((3 : ℝ) ^ (m - (k : ℤ) - 1)) := by
  let j := m - (k : ℤ) - 2
  let a := (3 : ℝ) ^ j
  have ha : 0 < a := by dsimp [a]; positivity
  let v (i : Fin d) : ℤ := round (((x i + t i) / 2) / a)
  let y := triadicLatticePoint j v
  have hcoord (i : Fin d) : |x i - y i| < a ∧ |t i - y i| < a := by
    have h₁ := abs_lt.mp (show |x i - t i| < a from (dist_pi_lt_iff ha).mp hxt i)
    have h₂ := abs_le.mp (perturb_round_coord ha ((x i + t i) / 2))
    change - (a / 2) ≤ (x i + t i) / 2 - y i ∧
      (x i + t i) / 2 - y i ≤ a / 2 at h₂
    exact ⟨abs_lt.mpr ⟨by linarith only [h₁, h₂], by linarith only [h₁, h₂]⟩,
      abs_lt.mpr ⟨by linarith only [h₁, h₂], by linarith only [h₁, h₂]⟩⟩
  have hxy : dist x y < a := (dist_pi_lt_iff ha).2 fun i => (hcoord i).1
  have hty : dist t y < a := (dist_pi_lt_iff ha).2 fun i => (hcoord i).2
  have hside : (3 : ℝ) ^ (m - (k : ℤ) - 1) = a * 3 := by
    rw [show m - (k : ℤ) - 1 = j + 1 by dsimp [j]; omega, zpow_add_one₀ (by norm_num)]
  refine ⟨v, mem_perturbGrid_iff.mpr ?_, hxy.le, ?_, ?_⟩
  · change y ∈ openCube 0 _
    rw [openCube_eq_supBall _ (by positivity), Metric.mem_ball] at hx ⊢
    have hsmall : a ≤ (3 : ℝ) ^ (m + 2) / 81 := by
      have hpow : (3 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (3 : ℝ) ^ (m + 2) by positivity)
      rw [perturb_parent_ratio, one_mul] at this
      linarith only [this]
    have hscale := mul_le_mul_of_nonneg_right hρ₁ (show 0 ≤ (3 : ℝ) ^ (m + 2) by positivity)
    linarith only [hx, hxy, hsmall, hscale, dist_triangle y x 0, dist_comm y x,
      (show 0 < (3 : ℝ) ^ (m + 2) by positivity)]
  · change x ∈ openCube y _
    rw [openCube_eq_supBall _ (by positivity), Metric.mem_ball, hside]
    linarith only [hxy, ha]
  · change t ∈ openCube y _
    rw [openCube_eq_supBall _ (by positivity), Metric.mem_ball, hside]
    linarith only [hty, ha]

end SpontaneousStochasticity.Perturb
