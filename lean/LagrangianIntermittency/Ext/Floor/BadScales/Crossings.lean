module

public import LagrangianIntermittency.Ext.Floor.BadScales.Defs
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Prelim.Defs.Seminorms

/-! # The test cubes of a crossing

The tested sites of a §9.4 crossing have closed test cubes inside the
annulus of `sections/06-floor.tex:145–147`. The crossing is also an admissible
path for ABK26 Appendix B. -/

public section

open Homogenization
open Algsuperdiff.Section5.Percolation Algsuperdiff.Section5.Support
open AnomalousScaling

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem floorBad_adj_of_nn {u v : Site d}
    (h : ∑ a, (u a - v a).natAbs = 1) : Adj u v := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    rw [← h]
    exact Finset.single_le_sum (f := fun a ↦ (u a - v a).natAbs)
      (fun _ _ ↦ Nat.zero_le _) ha
  · apply Nat.one_le_iff_ne_zero.2
    intro hzero
    have := siteDist_eq_zero_iff.1 hzero
    subst v
    simp only [sub_self, Int.natAbs_zero, Finset.sum_const_zero, Nat.zero_ne_one] at h

/-- A nearest-neighbour floor crossing satisfies the ABK path condition. -/
theorem IsFloorCrossing.isPathFrom {r : ℕ} {hr : 4 ≤ r} {Γ : List (Site d)}
    (h : IsFloorCrossing r hr Γ) : IsPathFrom r Γ := by
  cases Γ with
  | nil => exact h
  | cons u us =>
    change _ ∧ _ ∧ _ ∧ _ ∧ _ at h
    exact ⟨h.1.imp (fun _ _ ↦ floorBad_adj_of_nn), h.2.1, h.2.2.2.2⟩

/-- A site one nearest-neighbour step outside or inside of the lattice cube satisfies the outer coordinate bound. -/
theorem floorBad_outer_site_bound {r : ℕ} {u v : Site d} (hu : inCube r u)
    (h : ∑ b, (u b - v b).natAbs = 1) (a : Fin d) : 2 * (v a).natAbs ≤ 3 ^ r + 1 := by
  have ha := hu a
  have hab := (natAbs_sub_le_siteDist u v a).trans (floorBad_adj_of_nn h).le
  omega

/-- Coordinate bounds on every tested site of a crossing. -/
theorem floorBad_crossing_bounds {r : ℕ} {hr : 4 ≤ r} {Γ : List (Site d)}
    (h : IsFloorCrossing r hr Γ) {v : Site d} (hv : v ∈ Γ.tail) :
    (∃ a, 3 ^ r ≤ 2 * (v a).natAbs) ∧ ∀ a, 2 * (v a).natAbs ≤ 3 ^ (r + 1) + 1 := by
  cases Γ with
  | nil => simp at hv
  | cons u us =>
    change _ ∧ _ ∧ _ ∧ _ ∧ _ at h
    change v ∈ us at hv
    have hout := h.2.2.1 v hv
    simp only [inCube, not_forall, not_lt] at hout
    refine ⟨hout, fun a ↦ ?_⟩
    by_cases hpre : v ∈ us.dropLast
    · have hinside := h.2.2.2.1 v hpre a
      omega
    · have hne : us ≠ [] := List.ne_nil_of_mem hv
      have hvlast : v = us.getLast hne := by
        by_contra hn
        exact hpre (List.mem_dropLast_of_mem_of_ne_getLast hv hn)
      have hd : (u :: us).dropLast ≠ [] := by
        cases us <;> simp_all
      let w := (u :: us).dropLast.getLast hd
      have hw : w ∈ (u :: us).dropLast := List.getLast_mem hd
      have hd' : (u :: us).dropLast = u :: us.dropLast := by
        cases us <;> simp_all
      rw [hd'] at hw
      have hwinside : inCube (r + 1) w := by
        rcases List.mem_cons.1 hw with hwu | hw
        · intro b
          rw [hwu]
          exact (h.2.1 b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        · exact h.2.2.2.1 w hw
      have hadj := h.1.rel_getLast_dropLast hd
      rw [List.getLast_cons hne, ← hvlast] at hadj
      exact floorBad_outer_site_bound hwinside hadj a

/-- The closed cube at a tested site lies between the outer cube at scale `k`
and the closed inner cube at scale `k - 3`. -/
theorem IsFloorCrossing.closedCubeAt_subset {r : ℕ} {hr : 4 ≤ r}
    {Γ : List (Site d)} (h : IsFloorCrossing r hr Γ) {v : Site d} (hv : v ∈ Γ.tail)
    (x : Vec d) (k : ℤ) :
    closedCubeAt (x + latticePt (k - (r : ℤ) - 2) v) (k - (r : ℤ)) ⊆
      Metric.ball x ((3 : ℝ) ^ k / 2) \ closedCubeAt x (k - 3) := by
  obtain ⟨⟨a, ha⟩, hupper⟩ := floorBad_crossing_bounds h hv
  intro y hy
  rw [closedCubeAt_eq_closedBall, Metric.mem_closedBall,
    dist_pi_le_iff (by positivity)] at hy
  have hcoord (b : Fin d) :
      |y b - (x b + (3 : ℝ) ^ (k - (r : ℤ) - 2) * (v b : ℝ))| ≤
        (1 / 2 : ℝ) * (3 : ℝ) ^ (k - (r : ℤ)) := by
    simpa only [Real.dist_eq, Pi.add_apply, latticePt, Pi.smul_apply, smul_eq_mul] using hy b
  let s : ℝ := (3 : ℝ) ^ (k - (r : ℤ) - 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hpow (j : ℤ) : (3 : ℝ) ^ j =
      s * (3 : ℝ) ^ (j - (k - (r : ℤ) - 2)) := by
    dsimp only [s]
    rw [← zpow_add₀ (by norm_num)]
    congr 1
    omega
  have hi : (3 : ℝ) ^ (k - (r : ℤ)) = s * 9 := by
    rw [hpow (k - (r : ℤ)), show k - (r : ℤ) - (k - (r : ℤ) - 2) = 2 by omega]
    norm_num
  have hk : (3 : ℝ) ^ k = s * (9 * (3 : ℝ) ^ r) := by
    rw [hpow k, show k - (k - (r : ℤ) - 2) = (2 : ℤ) + (r : ℤ) by omega,
      zpow_add₀ (by norm_num), zpow_natCast]
    norm_num
  have hinn : (3 : ℝ) ^ (k - 3) = s * ((3 : ℝ) ^ r / 3) := by
    rw [hpow (k - 3), show k - 3 - (k - (r : ℤ) - 2) = (r : ℤ) - 1 by omega,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
  have hlarge : (81 : ℝ) ≤ (3 : ℝ) ^ r := by
    calc
      (81 : ℝ) = 3 ^ (4 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
  have htriangle (b : Fin d) :
      |y b - x b| ≤ s * |(v b : ℝ)| + s * (9 / 2) := by
    have ht := abs_add_le (s * (v b : ℝ)) (y b - (x b + s * (v b : ℝ)))
    rw [show s * (v b : ℝ) + (y b - (x b + s * (v b : ℝ))) = y b - x b by ring,
      abs_mul, abs_of_pos hs] at ht
    have hb := hcoord b
    change |y b - (x b + s * (v b : ℝ))| ≤ _ at hb
    rw [hi] at hb
    linarith
  have hcast (b : Fin d) : |(v b : ℝ)| = ((v b).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
    intro b
    rw [Real.dist_eq]
    refine (htriangle b).trans_lt ?_
    have hb : 2 * |(v b : ℝ)| ≤ 3 * (3 : ℝ) ^ r + 1 := by
      rw [hcast, ← pow_succ']
      exact_mod_cast hupper b
    rw [hk]
    have hgap : |(v b : ℝ)| + 9 / 2 < 9 * (3 : ℝ) ^ r / 2 := by linarith
    have := mul_lt_mul_of_pos_left hgap hs
    linarith
  · intro hyn
    rw [closedCubeAt_eq_closedBall, Metric.mem_closedBall,
      dist_pi_le_iff (by positivity)] at hyn
    have hu := hyn a
    rw [Real.dist_eq, hinn] at hu
    have ht := abs_sub (y a - x a) (y a - (x a + s * (v a : ℝ)))
    rw [show y a - x a - (y a - (x a + s * (v a : ℝ))) = s * (v a : ℝ) by ring,
      abs_mul, abs_of_pos hs] at ht
    have hb := hcoord a
    change |y a - (x a + s * (v a : ℝ))| ≤ _ at hb
    rw [hi] at hb
    have ha' : (3 : ℝ) ^ r ≤ 2 * |(v a : ℝ)| := by
      rw [hcast]
      exact_mod_cast ha
    have hgap : (3 : ℝ) ^ r / 6 + 9 / 2 < |(v a : ℝ)| := by linarith
    have := mul_lt_mul_of_pos_left hgap hs
    linarith

end LagrangianIntermittency
