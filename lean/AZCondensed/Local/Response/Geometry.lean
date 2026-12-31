module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! Geometry of response observation cubes and the parent-scale grid. -/

public section

open Homogenization Book.Ch02
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector

namespace AZCondensed.Local.Response

variable {d : ℕ}

/-- A proper response cube is interior by a quarter of the parent side. -/
theorem response_cube_interior {z : Vec d} {m L : ℤ}
    (hz : z ∈ cube 0 (m - 2)) (hL : L < m) :
    cube z L ⊆ cube 0 m ∧ ∀ x ∈ cube z L, ∀ a ∈ frontier (cube (0 : Vec d) m),
      (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a) := by
  have hLpow : (3 : ℝ) ^ L ≤ (3 : ℝ) ^ (m - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hLpow
  norm_num at hLpow
  have hz' := Prelim.mem_cube_iff_coord.1 hz
  have hxbound (x : Vec d) (hx : x ∈ cube z L) (i : Fin d) :
      |x i| < (3 : ℝ) ^ m / 4 := by
    have hi := Prelim.mem_cube_iff_coord.1 hx i
    have hj := hz' i
    simp only [Pi.zero_apply, sub_zero, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hj
    norm_num at hj
    calc
      |x i| = |(x i - z i) + z i| := by rw [sub_add_cancel]
      _ ≤ |x i - z i| + |z i| := abs_add_le _ _
      _ < _ := by linarith only [hi, hj, hLpow, show 0 < (3 : ℝ) ^ m by positivity]
  have hpow : 0 < (3 : ℝ) ^ m := by positivity
  constructor
  · intro x hx
    rw [Prelim.mem_cube_iff_coord]
    intro i
    simp only [Pi.zero_apply, sub_zero]
    linarith only [hxbound x hx i, hpow]
  · intro x hx a ha
    have hOpen : IsOpen (cube (0 : Vec d) m) := (Model.cube_isDomain 0 m).1
    have hn : a ∉ cube (0 : Vec d) m := by
      intro ham
      have he : a ∈ cube (0 : Vec d) m ∩ frontier (cube (0 : Vec d) m) := ⟨ham, ha⟩
      rw [hOpen.inter_frontier_eq] at he
      exact he
    rw [Prelim.mem_cube_iff_coord] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    simp only [Pi.zero_apply, sub_zero] at hi
    have htri := abs_add_le (a i - x i) (x i)
    rw [sub_add_cancel] at htri
    have hcoord : |a i - x i| ≤ vecNorm (x - a) := by
      rw [abs_sub_comm]
      have h : |(x - a) i| ≤ ‖x - a‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (x - a) i
      exact h.trans (norm_le_vecNorm (x - a))
    linarith only [hi, htri, hxbound x hx i, hcoord]

/-- The parent-scale response grid has only the origin in the inner cube. -/
theorem response_center_eq_zero_of_grid {z : Vec d} {m : ℤ}
    (hz : z ∈ cube 0 (m - 2))
    (hgrid : ∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (m - 2) * k i) : z = 0 := by
  obtain ⟨k, rfl⟩ := hgrid
  funext i
  have h := Prelim.mem_cube_iff_coord.1 hz i
  have hpos : 0 < (3 : ℝ) ^ (m - 2) := by positivity
  simp only [Pi.zero_apply, sub_zero, abs_mul, abs_of_pos hpos] at h
  have hk : |(k i : ℝ)| < 1 / 2 := by
    apply (lt_of_mul_lt_mul_left _ hpos.le)
    simpa only [mul_comm (1 / 2 : ℝ)] using h
  have hn : |k i| < 1 := by
    exact_mod_cast (show |(k i : ℝ)| < 1 by linarith)
  have hab : |k i| = 0 := by have := abs_nonneg (k i); omega
  have hki : k i = 0 := abs_eq_zero.mp hab
  simp [hki]

/-- The response observation cube lies in its parent, with equality in the
zero-gap case. -/
theorem cube_response_subset {z : Vec d} {m : ℤ} {g : ℕ}
    (hz : z ∈ cube 0 (m - 2))
    (hgrid : ∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (m - (g : ℤ) - 2) * k i) :
    cube z (m - (g : ℤ)) ⊆ cube (0 : Vec d) m := by
  by_cases hg : g = 0
  · subst g
    simp only [Nat.cast_zero, sub_zero] at hgrid ⊢
    obtain rfl := response_center_eq_zero_of_grid hz hgrid
    exact le_rfl
  · exact (response_cube_interior hz (show m - (g : ℤ) < m by omega)).1

/-- The Euclidean diameter of the observation cube is at most its side times √d. -/
theorem response_cube_diameter_le {z x y : Vec d} {L : ℤ}
    (hx : x ∈ cube z L) (hy : y ∈ cube z L) :
    vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ L := by
  refine (vecNorm_le_sqrt_dim_mul_norm (x - y)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  calc
    |x i - y i| = |(x i - z i) + (z i - y i)| := by ring_nf
    _ ≤ |x i - z i| + |z i - y i| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_sub_comm (z i) (y i)]
      linarith only [Prelim.mem_cube_iff_coord.1 hx i, Prelim.mem_cube_iff_coord.1 hy i]

end AZCondensed.Local.Response
