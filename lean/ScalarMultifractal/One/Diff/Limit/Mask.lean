module

public import ScalarMultifractal.One.Diff.Core.Weight
public import ScalarMultifractal.One.Diff.Limit.RampWeight
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Balance.Rigid.Avg
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Family

/-! # The ramp controls the mask (Section 14.2, Step 7)

Source: `sections/14b-one.tex:533-537`, display `e.dif4.mask`. If the mask of the super-block `t + 1` is zero at a cell
of `A_*`, then all points of the cell are near the faces of the super-block `t`. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.One.Diff.Core
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ} {G : BlockGrid} {d₁ : ℕ}

/-- A zero mask of the super-block `t + 1` puts the cell near the faces of the super-block `t`. -/
theorem mem_rampSet_of_not_deepMask {t T : ℕ} {L : ℤ} (hLt : L ≤ G.top (t + 1) - 2) (hLb : L ≤ G.buf t)
    {p : Fin d → ℤ} (h : ¬ deepMask G d₁ (t + 1) (latticePt L p)) {x : Vec d} (hx : x ∈ cube (latticePt L p) L) :
    x ∈ rampSet G.buf G.top d₁ t T := fun hsub ↦ h <| by
  have hc : cellOf L x = cellOf L (latticePt L p) :=
    (cellOf_eq_of_mem hx).trans (cellOf_eq_of_mem (Cells.latticePt_mem_cube L p)).symm
  rw [ivbal_cellOf_mono hLb hc] at hsub
  refine Set.Subset.trans (fun y hy ↦ ?_) hsub
  have h1 := Cells.mem_closure_cube_cellOf (G.top (t + 1) - 2) x
  rw [IntermittentField.Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm, ivbal_cellOf_mono hLt hc, norm_sub_rev] at h1
  have h2 := mem_cube_iff_norm_sub_lt.1 hy
  rw [cellCentre] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub y (latticePt (G.top (t + 1) - 2)
    (cellOf (G.top (t + 1) - 2) (latticePt (d := d) L p))) x
  have h4 : (3 : ℝ) ^ (G.top (t + 1) - 2) ≤ (3 : ℝ) ^ (G.top (t + 1) + d₁ + 6) :=
    zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h5 := rampMargin_pos G.top d₁ T
  rw [Metric.mem_ball, dist_eq_norm, rampRadius]
  linarith

open Classical in
/-- **The mask**: the weight of the ramp is at least `(1 + a)` to the number of zero masks. -/
theorem pow_card_le_rampWeight {a : ℝ≥0∞} (hs1 : 1 ≤ G.s₁) (hM : 0 < G.M) {T : ℕ} (hT : 1 ≤ T) {p : Fin d → ℤ}
    {x : Vec d} (hx : x ∈ cube (latticePt (G.top T - 2) p) (G.top T - 2)) (hx0 : x ∈ cube 0 (-2)) :
    (1 + a) ^ ((Finset.range T).filter fun t ↦ ¬ deepMask G d₁ t (latticePt (d := d) (G.top T - 2) p)).card ≤
      rampWeight a G.buf G.top d₁ T x := by
  obtain ⟨T, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by lia⟩
  have hdom : x ∈ rampDomain G.top d₁ (T + 1) := by
    refine mem_ball_zero_iff.2 ?_
    have h1 := mem_cube_iff_norm_sub_lt.1 hx0
    rw [sub_zero] at h1
    norm_num at h1
    linarith [rampMargin_pos G.top d₁ (T + 1)]
  rw [rampWeight, Set.indicator_of_mem hdom, Pi.one_apply, one_mul, rampProd]
  set S := (Finset.range (T + 1)).filter fun t ↦ x ∈ rampSet G.buf G.top d₁ t (T + 1)
  have hcard : ((Finset.range (T + 1)).filter fun t ↦
      ¬ deepMask G d₁ t (latticePt (d := d) (G.top (T + 1) - 2) p)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ t - 1) (fun t ht ↦ ?_) fun t ht t' ht' h ↦ ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      cases t with
      | zero => exact absurd trivial h2
      | succ t =>
        have h1 := Finset.mem_range.1 h1
        have h3 := (G.top_strictAnti hM).antitone (show t + 1 ≤ T + 1 by lia)
        have h4 := G.top_succ_add_le hs1 t
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by simp only [Nat.add_sub_cancel]; lia),
          mem_rampSet_of_not_deepMask (by lia) (by lia) h2 hx⟩)
    · have h0 {s : ℕ} (hs : s ∈ (((Finset.range (T + 1)).filter fun t ↦
          ¬ deepMask G d₁ t (latticePt (d := d) (G.top (T + 1) - 2) p) : Finset ℕ) : Set ℕ)) : s ≠ 0 := by
        rintro rfl
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2 trivial
      have := h0 ht
      have := h0 ht'
      simp only at h
      lia
  calc _ ≤ (1 + a) ^ S.card := pow_le_pow_right₀ le_self_add hcard
    _ = ∏ t ∈ S, (1 + a * (rampSet G.buf G.top d₁ t (T + 1)).indicator 1 x) := by
        rw [Finset.prod_congr rfl fun t ht ↦ by
          rw [Set.indicator_of_mem (Finset.mem_filter.1 ht).2, Pi.one_apply, mul_one], Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun _ _ _ ↦ le_self_add

open Classical in
/-- The weight of the core is `(1 + a)` to the number of masked failures. -/
theorem pow_card_le_coreWeight {a : ℝ≥0∞} {F : ℕ → Vec d → Set (ℤ → ShellField d)} (T : ℕ) (x : Vec d)
    (ω : ℤ → ShellField d) :
    (1 + a) ^ ((Finset.range T).filter fun t ↦ ω ∈ maskedFail G d₁ F t x).card ≤ coreWeight a G d₁ F T x ω := by
  calc _ = ∏ t ∈ (Finset.range T).filter fun t ↦ ω ∈ maskedFail G d₁ F t x,
        (1 + a * (maskedFail G d₁ F t x).indicator 1 ω) := by
        rw [Finset.prod_congr rfl fun t ht ↦ by
          rw [Set.indicator_of_mem (Finset.mem_filter.1 ht).2, Pi.one_apply, mul_one], Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun _ _ _ ↦ le_self_add

end ScalarMultifractal.One.Diff.Limit
