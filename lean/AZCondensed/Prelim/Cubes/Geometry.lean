module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Sobolev.Foundations.AxisCube
import Mathlib.Order.Interval.Set.LinearOrder
import Algsuperdiff.Section4.Provider.ExcessDecay.CubeMoments

/-! # Geometry of translated triadic cubes

The ambient norm on `Vec d` is the maximum of the coordinate norms.
Adapted from `AnomalousScaling/Prelim/Shell/Tail.lean` (coordinate membership formula). -/

public section

open Homogenization MeasureTheory
open scoped Pointwise

namespace AZCondensed.Prelim

variable {d : ℕ}

theorem mem_cube_iff_coord {x z : Vec d} {l : ℤ} :
    x ∈ cube z l ↔ ∀ i, |x i - z i| < (1 / 2) * (3 : ℝ) ^ l := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, abs_lt, neg_mul]
  constructor <;> intro h i <;> simpa only [sub_eq_neg_add] using h i

theorem cube_eq_axisCube (z : Vec d) (l : ℤ) :
    cube z l = axisCube (fun i ↦ z i - (3 : ℝ) ^ l / 2) ((3 : ℝ) ^ l) := by
  ext x
  rw [mem_cube_iff_coord, axisCube, Set.mem_pi]
  simp only [Set.mem_univ, true_implies, Set.mem_Ioo, abs_lt]
  constructor <;> intro h i <;> obtain ⟨hl, hr⟩ := h i <;>
    exact ⟨by linarith only [hl], by linarith only [hr]⟩

theorem volume_cube_toReal (z : Vec d) (l : ℤ) :
    (volume (cube z l)).toReal = ((3 : ℝ) ^ l) ^ d := by
  rw [cube_eq_axisCube]
  exact Algsuperdiff.Section4.Provider.ExcessDecay.volume_axisCube_toReal _ (by positivity)

/-- Equation (2.1). Inclusion of translated cubes is equivalent to the coordinate-radius bound. -/
theorem cube_subset_cube_iff {l m : ℤ} (hlm : l ≤ m) (z y : Vec d) :
    cube z l ⊆ cube y m ↔ 2 * ‖z - y‖ ≤ (3 : ℝ) ^ m - (3 : ℝ) ^ l := by
  have hp : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
  have hm : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) hlm
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2),
    pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2)]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  constructor
  · intro h i
    have hs : Set.Ioo (z i - (3 : ℝ) ^ l / 2) (z i + (3 : ℝ) ^ l / 2) ⊆
        Set.Ioo (y i - (3 : ℝ) ^ m / 2) (y i + (3 : ℝ) ^ m / 2) := by
      intro t ht
      let x : Vec d := Function.update z i t
      have hx : x ∈ cube z l := by
        rw [mem_cube_iff_coord]
        intro j
        by_cases hji : j = i
        · subst j
          simp only [x, Function.update_self, abs_lt]
          exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
        · simpa only [x, Function.update_of_ne hji, sub_self, abs_zero] using
            (show (0 : ℝ) < (1 / 2) * (3 : ℝ) ^ l by positivity)
      have hi := abs_lt.1 (mem_cube_iff_coord.1 (h hx) i)
      simp only [x, Function.update_self] at hi
      exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
    obtain ⟨ha, hb⟩ := (Set.Ioo_subset_Ioo_iff (by linarith only [hp])).1 hs
    exact abs_le.2 ⟨by linarith only [ha], by linarith only [hb]⟩
  · intro h x hx
    rw [mem_cube_iff_coord] at hx ⊢
    intro i
    calc
      |x i - y i| = |(x i - z i) + (z i - y i)| := by congr 1; ring
      _ ≤ |x i - z i| + |z i - y i| := abs_add_le _ _
      _ < (1 / 2) * (3 : ℝ) ^ m := by linarith only [hx i, h i]

end AZCondensed.Prelim
