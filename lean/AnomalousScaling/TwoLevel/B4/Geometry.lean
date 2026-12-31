module

public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.TwoLevel.Defs.Partition
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Geometry of the chain (3) oscillations

At points of the small comparison cube the oscillation boxes through
scale `L-1` lie inside the child. Thus they use the same domain in the
parent and the child, as required in AZ 09:554.
-/

public section

open Homogenization

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoRem_local_cube_subset {y z : Vec d} {L j l : ℤ}
    (hzy : ‖z - y‖ ≤ (3 : ℝ) ^ (L - 2) / 2)
    (hj : j ≤ L - 5) (hl : l ≤ L - 1) {x : Vec d} (hx : x ∈ cube z j) :
    cube x l ⊆ cube y L := by
  intro p hp
  rw [mem_cube_iff_norm_sub_lt] at hx hp ⊢
  have hj' := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show j ≤ L - 2 by omega)
  have hl' := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hl
  have hz : (3 : ℝ) ^ (L - 2) = (3 : ℝ) ^ L / 9 := by
    rw [zpow_sub₀ three_ne_zero]
    norm_num
  have hL : (3 : ℝ) ^ (L - 1) = (3 : ℝ) ^ L / 3 :=
    zpow_sub_one₀ three_ne_zero _
  calc
    ‖p - y‖ ≤ ‖p - x‖ + ‖x - z‖ + ‖z - y‖ := by
      calc
        ‖p - y‖ ≤ ‖p - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖p - x‖ + (‖x - z‖ + ‖z - y‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
        _ = _ := (add_assoc _ _ _).symm
    _ < (3 : ℝ) ^ L / 2 := by
      rw [hz] at hj' hzy
      rw [hL] at hl'
      linarith only [hx, hp, hj', hl', hzy, zpow_pos (three_pos (α := ℝ)) L]

/-- At the scales used for the fine oscillations in chain (3), the parent and
child averaged oscillations agree on the chain cube. -/
theorem twoRem_averagedOscillation_eq_parent {n L' L m : ℤ} (hLm : L < m)
    (i : pairIndex d n L' L m) {j l : ℤ} (hj : j ≤ L - 5) (hl : l ≤ L - 1)
    (φ : Vec d → ℝ) :
    let b := latticePt n (0 : Fin d → ℤ)
    let y := latticePt n i.1.1
    let z := latticePt n i.1.2
    averagedOscillation y L l φ (cube z j) = averagedOscillation b m l φ (cube z j) := by
  intro b y z
  have hy : cube y L ⊆ cube b m :=
    (subcube_subset_cube (x := 0) le_rfl hLm.le (by simpa using i.2.1)).2.1
  have hzy := (twoLevel_pairIndex_centre_bounds hLm i).2
  unfold averagedOscillation
  congr 1
  unfold volumeAverage
  congr 1
  apply MeasureTheory.setIntegral_congr_fun (cube_isDomain z j).1.measurableSet
  intro x hx
  have hlocal : cube x l ⊆ cube y L := twoRem_local_cube_subset hzy hj hl hx
  change cubeOscillation (cube x l ∩ cube y L) (min l L) φ ^ 2 =
    cubeOscillation (cube x l ∩ cube b m) (min l m) φ ^ 2
  rw [Set.inter_eq_left.2 hlocal, Set.inter_eq_left.2 (hlocal.trans hy),
    min_eq_left (by omega : l ≤ L), min_eq_left (by omega : l ≤ m)]

/-- The two centres of a pair belong to the lattice for error expansions at
the configuration cutoff. The parent centre belongs to it with index zero. -/
theorem twoRem_pair_lattice_centres {n L' L m : ℤ} {h J0 Nstar h3 : ℕ}
    (hs : IsTwoScales n h J0 Nstar h3 L' L m) (i : pairIndex d n L' L m) :
    let c := L' - h3
    ∃ z z' : Fin d → ℤ, latticePt n i.1.1 = latticePt (c - 2) z ∧
      latticePt n i.1.2 = latticePt (c - 2) z' := by
  intro c
  have hc : c ≤ L' := sub_le_self _ (Int.natCast_nonneg _)
  have hcn : n + 2 ≤ c := hs.2.2.2.2.2.2.2.1
  have hy (k : Fin d) : (3 : ℤ) ^ (c - 2 - n).toNat ∣ i.1.1 k :=
    (pow_dvd_pow 3 (Int.toNat_le_toNat (by have := hs.order.2.1; omega))).trans (i.2.1.1 k)
  have hz (k : Fin d) : (3 : ℤ) ^ (c - 2 - n).toNat ∣ i.1.2 k := by
    have H := (pow_dvd_pow 3 (Int.toNat_le_toNat (show c - 2 - n ≤ L' - 2 - n by omega))).trans
      (i.2.2.1 k)
    simpa only [Pi.sub_apply, sub_add_cancel] using dvd_add H (hy k)
  obtain ⟨z, hz₁⟩ := (rootWindow n c i.1.1 hcn hy).centre_mem
  obtain ⟨z', hz₂⟩ := (rootWindow n c i.1.2 hcn hz).centre_mem
  exact ⟨z, z', hz₁, hz₂⟩


end AnomalousScaling.TwoLevel
