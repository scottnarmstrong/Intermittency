module

public import AnomalousScaling.Model.Core.Cubes
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Tactic.Linarith

/-!
# Cube covering for the shell column estimate

In the shell moment bound of `sections/07-root.tex:365–367`, a cube of
scale `l` can be covered by `3^(d (l-k)_+)` closed cubes of scale `k`.
-/

public section

open Homogenization

namespace AnomalousScaling.Root

private theorem countA_mem_closure_cube {d : ℕ} (x y : Vec d) (k : ℤ)
    (hy : ‖y - x‖ ≤ (3 : ℝ) ^ k / 2) : y ∈ closure (cube x k) := by
  have he : cube x k = Metric.ball x ((3 : ℝ) ^ k / 2) := by
    ext z
    rw [mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_eq_norm]
  rw [he, closure_ball _ (half_pos (zpow_pos three_pos _)).ne', Metric.mem_closedBall, dist_eq_norm]
  exact hy

/-- A cube as covered by the closures of its lattice subcubes. If the covering
scale is larger, one cube suffices. -/
theorem exists_countA_cube_cover {d : ℕ} (x : Vec d) (l k : ℤ) :
    ∃ z : Fin (3 ^ (d * (l - k).toNat)) → Vec d,
      cube x l ⊆ ⋃ j, closure (cube (z j) k) := by
  by_cases hk : k ≤ l
  swap
  · have hn : (l - k).toNat = 0 := by omega
    rw [hn, mul_zero, pow_zero]
    refine ⟨fun _ ↦ x, fun y hy ↦ Set.mem_iUnion.2 ⟨0, subset_closure ?_⟩⟩
    rw [mem_cube_iff_norm_sub_lt] at hy ⊢
    exact hy.trans_le (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (le_of_not_ge hk)) two_pos.le)
  let N := 3 ^ (l - k).toNat
  have hN : 0 < N := by dsimp only [N]; positivity
  have hscale : (3 : ℝ) ^ l = (3 : ℝ) ^ k * (N : ℝ) := by
    nth_rw 1 [show l = k + ((l - k).toNat : ℤ) by omega]
    rw [zpow_add₀ three_ne_zero, zpow_natCast]
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
  let a := (3 : ℝ) ^ k
  have ha : 0 < a := zpow_pos three_pos _
  let f (j : Fin d → Fin N) : Vec d := fun t ↦ x t + a * ((j t : ℝ) + 1 / 2 - (N : ℝ) / 2)
  have hc : Fintype.card (Fin d → Fin N) = 3 ^ (d * (l - k).toNat) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    dsimp only [N]
    rw [← pow_mul, mul_comm]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨f ∘ e.symm, fun y hy ↦ ?_⟩
  let q (j : Fin d) : ℝ := (y j - x j) / a + (N : ℝ) / 2
  have hq (j : Fin d) : 0 ≤ q j ∧ q j < N := by
    rw [mem_cube_iff_norm_sub_lt, hscale] at hy
    have h := (norm_le_pi_norm (y - x) j).trans_lt hy
    change ‖y j - x j‖ < a * (N : ℝ) / 2 at h
    rw [Real.norm_eq_abs, abs_lt] at h
    have hm : -(N : ℝ) / 2 < (y j - x j) / a := by
      rw [lt_div_iff₀ ha]
      linarith only [h.1]
    have hp : (y j - x j) / a < (N : ℝ) / 2 := by
      rw [div_lt_iff₀ ha]
      linarith only [h.2]
    dsimp only [q]
    constructor <;> linarith only [hm, hp]
  let p (j : Fin d) : Fin N := ⟨⌊q j⌋.toNat, by
    have ht := Int.floor_lt.2 (hq j).2
    omega⟩
  refine Set.mem_iUnion.2 ⟨e p, ?_⟩
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  apply countA_mem_closure_cube
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ a / 2 by positivity)).2 fun j ↦ ?_
  have hpc : (p j : ℝ) = (⌊q j⌋ : ℝ) := by
    change ((⌊q j⌋.toNat : ℕ) : ℝ) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.2 (hq j).1)]
  have he : y j - f p j = a * (q j - (⌊q j⌋ : ℝ) - 1 / 2) := by
    dsimp only [f]
    rw [hpc]
    have hqmul : a * q j = y j - x j + a * ((N : ℝ) / 2) := by
      dsimp only [q]
      rw [mul_add, mul_div_cancel₀ _ ha.ne']
    linarith only [hqmul]
  change ‖y j - f p j‖ ≤ _
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
  have hb : |q j - (⌊q j⌋ : ℝ) - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le (q j), Int.lt_floor_add_one (q j)]
  exact (mul_le_mul_of_nonneg_left hb ha.le).trans_eq (by ring)

end AnomalousScaling.Root
