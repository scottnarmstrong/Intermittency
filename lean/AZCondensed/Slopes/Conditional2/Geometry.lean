module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains

/-! # Interior margins of the cubes in a slope triple -/

public section

open Homogenization Homogenization.Book.Ch02

namespace AZCondensed.Slopes

variable {d : ℕ}

theorem slope_subcube_interior {z y : Vec d} {m l : ℤ}
    (hy : y ∈ cube z (m - 2)) (hl : l < m) {x : Vec d} (hx : x ∈ cube y l) :
    x ∈ cube z m ∧ ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a) := by
  have hp (j : ℤ) : (3 : ℝ) ^ (m - j) = 3 ^ m / 3 ^ j :=
    zpow_sub₀ (by norm_num) _ _
  have hs : (3 : ℝ) ^ l ≤ 3 ^ m / 3 := by
    simpa only [hp, zpow_one] using zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num)
      (show l ≤ m - 1 by omega)
  have hc (i : Fin d) : |x i - z i| < (2 / 9) * (3 : ℝ) ^ m := by
    have hu := Prelim.mem_cube_iff_coord.1 hx i
    have hv := Prelim.mem_cube_iff_coord.1 hy i
    have ht := abs_add_le (x i - y i) (y i - z i)
    rw [sub_add_sub_cancel] at ht
    rw [hp, show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num] at hv
    linarith only [hu, hv, ht, hs]
  have hm : 0 < (3 : ℝ) ^ m := by positivity
  refine ⟨Prelim.mem_cube_iff_coord.2 fun i ↦ (hc i).trans (by linarith only [hm]), ?_⟩
  intro a ha
  have ha' : a ∉ cube z m := by
    have hopen : IsOpen (cube z m) := (Model.cube_isDomain z m).1
    rw [hopen.frontier_eq] at ha
    exact ha.2
  rw [Prelim.mem_cube_iff_coord] at ha'
  push Not at ha'
  obtain ⟨i, hi⟩ := ha'
  have ht := abs_add_le (a i - x i) (x i - z i)
  rw [sub_add_sub_cancel, abs_sub_comm (a i) (x i)] at ht
  exact (show (3 : ℝ) ^ m / 4 ≤ |x i - a i| by
    linarith only [ht, hi, hc i, hm]).trans
      (PiLp.norm_apply_le (WithLp.toLp 2 (x - a) : EuclideanSpace ℝ (Fin d)) i)

theorem slope_vecNorm_sub_le_of_mem_cube {z x y : Vec d} {l : ℤ}
    (hx : x ∈ cube z l) (hy : y ∈ cube z l) :
    vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ l := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin d, ((3 : ℝ) ^ l) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq, Pi.sub_apply]
      have h := abs_lt.1 (Prelim.mem_cube_iff_coord.1 hx i)
      have h' := abs_lt.1 (Prelim.mem_cube_iff_coord.1 hy i)
      exact sq_le_sq' (by linarith only [h.1, h'.2]) (by linarith only [h.2, h'.1])
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end AZCondensed.Slopes
