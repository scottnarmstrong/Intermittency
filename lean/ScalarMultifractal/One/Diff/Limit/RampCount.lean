module

public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.One.Diff.Limit.RampWeight
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Inviscid.Balance.Rigid.Avg
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.ExceptionalLeaves.Interior
import ScalarMultifractal.One.Blocks.Scales

/-! # The cells near the faces (Section 14.2, Step 7, the count)

Source: `sections/14b-one.tex:551-552`. Among the cells of scale `m` of a cell of scale `L`, the fraction of those
which contain a point near the faces of the scale `s` is at most `8 d 3^{-D}`, if the radius is at most `3^{s-D}`. -/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- The faces near a point of a cell of scale `m` are near the centre of the cell. -/
private theorem not_subset_of_nearFace {m o s : ℤ} (hmo : m ≤ o) (hos : o ≤ s) {ρ : ℝ} (hρ : ρ ≤ (3 : ℝ) ^ o)
    {c x : Vec d} (hx : cellOf m x = cellOf m c) (h : NearFace s ρ x) :
    ¬ cube (latticePt o (cellOf o c)) (o + 1) ⊆ cube (latticePt s (cellOf s c)) s := fun hc ↦ h <| by
  have hs {n : ℤ} (hn : m ≤ n) : cellOf n x = cellOf n c := ivbal_cellOf_mono hn hx
  rw [hs (hmo.trans hos)]
  refine Set.Subset.trans (fun y hy ↦ mem_cube_iff_norm_sub_lt.2 ?_) hc
  have h1 := Cells.mem_closure_cube_cellOf o x
  rw [IntermittentField.Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm, hs hmo] at h1
  have h2 := norm_sub_le_norm_sub_add_norm_sub y x (latticePt o (cellOf o c))
  have h3 : ‖y - x‖ < ρ := by rw [← dist_eq_norm]; exact hy
  rw [zpow_add_one₀ three_ne_zero]
  linarith

open Classical in
/-- **The count.** -/
theorem sum_nearFace_le [NeZero d] {L s o m : ℤ} {D : ℕ} (hmo : m ≤ o) (hos : o ≤ s - D) (hsL : s ≤ L - D)
    {ρ : ℝ} (hρ : ρ ≤ (3 : ℝ) ^ o) (z : Fin d → ℤ) :
    ∑ I ∈ cubeCells z L m (by lia), (if ∃ x ∈ I, NearFace s ρ x then (1 : ℝ) else 0) ≤
      8 * d * (3 : ℝ) ^ (-(D : ℤ)) * (3 : ℝ) ^ (d * (L - m).toNat) := by
  have hmL : m ≤ L := by lia
  have hfin := finite_cellIndex d m L
  let S : ℕ → ℤ := fun j ↦ if j = 0 then L else if j = 1 then s else m
  let O : ℕ → ℤ := fun j ↦ if j = 0 then s else o
  have h := ExceptionalLeaves.cellAvg_outer_layers_le (d := d) (n := 2) (D := D) (m := m) (s := S) (o := O)
    (by intro j hj; interval_cases j <;> simp [S, O, hmo]) (by intro j hj; interval_cases j <;> simp [S, O, hos, hsL])
    (by simp [S]) z 1
  have h0 : S 0 = L := rfl
  rw [h0, cellAvg, Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow hmL, pow_one, div_le_iff₀ (by positivity),
    finsum_set_coe_eq_finsum_mem (cellIndex d m L) (f := fun y ↦ if 1 ≤ ((Finset.range 2).filter fun j ↦
        ¬ cube (latticePt (O j) (cellOf (O j) (latticePt L z + latticePt m y))) (O j + 1) ⊆
          cube (latticePt (S j) (cellOf (S j) (latticePt L z + latticePt m y))) (S j)).card then (1 : ℝ) else 0),
    finsum_mem_eq_finite_toFinset_sum _ hfin] at h
  rw [Cells.sum_cubeCells]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (h.trans_eq ?_)
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · obtain ⟨x, hx, hxn⟩ := h1
      refine absurd ?_ h2
      refine Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨by simp, ?_⟩⟩
      refine not_subset_of_nearFace (m := m) hmo (by lia) hρ ?_ hxn
      rw [Cells.latticePt_add_latticePt hmL] at hx ⊢
      rw [cellOf_eq_of_mem hx, gnsplit_cellOf_latticePt]
    · exact zero_le_one
    · exact le_rfl
  · push_cast; ring

end ScalarMultifractal.One.Diff.Limit
