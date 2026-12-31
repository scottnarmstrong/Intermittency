module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cubeAverage
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Exponents.Quenched.Interp
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Split.Start.Geom
import IntermittentField.Variance.Main.Cells
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import ScalarMultifractal.Dimension.Local.Setting.Geometry
import ScalarMultifractal.Increments.Cells

/-! # Averages over the cells for the weighted recursion (Lemma 5.4)

Source: `sections/05-dimension.tex:196-209`. The recursion is written for averages over the cells
instead of the sums of the source: with `τ(I) = |I| y_I` the weights `3^{-d(1-q)(ι + j M_b)}` of the
source are exactly the ones which turn the sum of `τ(I)^q` into the average of `y_I^q`. A cell is
given by its centre. Four facts are used: the averages over nested families, Jensen's inequality,
the bound of the power of an average over an unaligned cube by the neighbouring cells, and the
fact that a cell is the neighbour of at most as many cells as it has neighbours. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField

namespace ScalarMultifractal.WeightedRecursion

variable {d : ℕ}

/-- The average over the cells of `c + □_l` is the average over the cells of scale `k` of the
averages over their cells. -/
theorem cellAvg_nested {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) (F : Vec d → ℝ) (c : Vec d) :
    (cellAvg (cellIndex d n l) fun y ↦ F (c + latticePt n y)) =
      cellAvg (cellIndex d k l) fun v ↦ cellAvg (cellIndex d n k) fun y ↦
        F (c + latticePt k v + latticePt n y) := by
  rw [crvar2_cellAvg_group hnk hkl]
  simp only [crvar2Equiv_val, crvar2Fine, latticePt_add, crvar2_latticePt_smul hnk, add_assoc]

/-- The average over the cells of `c + □_k` of `(⨍_Q f)^q` is at most `(⨍_{c + □_k} f)^q`. -/
theorem cellAvg_volumeAverage_rpow_le {n k : ℤ} (hnk : n ≤ k) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y) (c : Vec d)
    (hint : IntegrableOn f (cube c k)) :
    (cellAvg (cellIndex d n k) fun y ↦ volumeAverage (cube (c + latticePt n y) n) f ^ q) ≤
      volumeAverage (cube c k) f ^ q := by
  rw [volumeAverage_cube_eq_cellAvg hnk c hint]
  have h := quenched_cellAvg_rpow_le (finite_cellIndex d n k)
    (x := fun y ↦ volumeAverage (cube (c + latticePt n y) n) f)
    (fun y ↦ compare_average_nonneg hf) hq.1 hq.2.le
  simp only [Real.rpow_one, div_one] at h
  exact h

/-- **The neighbours.** If `x' + □_l ⊆ x + □_{l+1}`, then `(⨍_{x' + □_l} f)^q` is at most the sum
of `(⨍_{Q} f)^q` over the `3^d` cells `Q` of scale `l` of `x + □_{l+1}`. -/
theorem volumeAverage_rpow_le_neighbours {l : ℤ} {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y) {x x' : Vec d} (hx : cube x' l ⊆ cube x (l + 1))
    (hint : IntegrableOn f (cube x (l + 1))) :
    volumeAverage (cube x' l) f ^ q ≤ 3 ^ d * cellAvg (cellIndex d l (l + 1)) fun s ↦
      volumeAverage (cube (x + latticePt l s) l) f ^ q := by
  have := (finite_cellIndex d l (l + 1)).fintype
  have hcard : (Fintype.card (cellIndex d l (l + 1)) : ℝ) = 3 ^ d := by
    rw [← Nat.card_eq_fintype_card, nat_card_cellIndex (by lia), add_sub_cancel_left]
    simp
  have h3 : (0 : ℝ) < 3 ^ d := by positivity
  have hvol := Dimension.Local.volume_cube_add_nat x x' l 1
  rw [mul_one, Nat.cast_one] at hvol
  have hle : volumeAverage (cube x' l) f ≤
      ∑ s : cellIndex d l (l + 1), volumeAverage (cube (x + latticePt l s) l) f := by
    have h := volumeAverage_cube_eq_cellAvg (by lia : l ≤ l + 1) x hint
    rw [crvar2_cellAvg_eq, hcard, volumeAverage, hvol, mul_inv, mul_assoc] at h
    refine le_trans ?_ (mul_left_cancel₀ (inv_ne_zero h3.ne') h).le
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hint (ae_of_all _ hf) hx.eventuallyLE)
      (inv_nonneg.2 ENNReal.toReal_nonneg)
  rw [crvar2_cellAvg_eq, hcard, mul_inv_cancel_left₀ h3.ne']
  refine (Real.rpow_le_rpow (compare_average_nonneg hf) hle hq.1.le).trans ?_
  exact Finset.le_sum_of_subadditive_on_pred (fun t : ℝ ↦ t ^ q) (fun t ↦ 0 ≤ t)
    (Real.zero_rpow hq.1.ne').le
    (fun a b ha hb ↦ Real.rpow_add_le_add_rpow ha hb hq.1.le hq.2.le)
    (fun a b ha hb ↦ add_nonneg ha hb) _ (s := Finset.univ) fun s _ ↦ compare_average_nonneg hf

/-- **Counting the neighbours.** The average over the cells `I` of `c + □_k` of the average of
`H ≥ 0` over the neighbours of `I` in `c + □_k` is at most the average of `H`. -/
theorem cellAvg_neighbours_le {n k m : ℤ} (c : Vec d) {H : Vec d → ℝ} (hH : ∀ x, 0 ≤ H x) :
    (cellAvg (cellIndex d n k) fun y ↦ cellAvg (cellIndex d n m) fun s ↦
        (cube c k).indicator H (c + latticePt n y + latticePt n s)) ≤
      cellAvg (cellIndex d n k) fun y ↦ H (c + latticePt n y) := by
  classical
  have hS := finite_cellIndex d n m
  have hT := finite_cellIndex d n k
  have hN : (0 : ℝ) < (cellIndex d n m).ncard :=
    Nat.cast_pos.2 ((Set.ncard_pos hS).2 ⟨0, crvar2_zero_mem n m⟩)
  -- one translation
  have hone (s : Fin d → ℤ) :
      ∑ y ∈ hT.toFinset, (cube c k).indicator H (c + latticePt n y + latticePt n s) ≤
        ∑ y ∈ hT.toFinset, H (c + latticePt n y) := by
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_injOn (· + s) (add_left_injective s).injOn ?_ (fun y _ ↦ ?_)
      fun y _ _ ↦ hH _
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      have h := Set.mem_of_indicator_ne_zero (Finset.mem_filter.1 hy).2
      rw [add_assoc, ← latticePt_add] at h
      exact hT.mem_toFinset.2 (TwoLevel.two_window_grid_centre_mem_iff.1 h)
    · rw [latticePt_add, ← add_assoc]
      exact Set.indicator_le_self' (fun x _ ↦ hH x) _
  rw [quenched_cellAvg_eq hT fun y ↦ cellAvg (cellIndex d n m) fun s ↦
      (cube c k).indicator H (c + latticePt n y + latticePt n s.1),
    quenched_cellAvg_eq hT fun y ↦ H (c + latticePt n y)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun y _ ↦ quenched_cellAvg_eq hS fun s ↦
      (cube c k).indicator H (c + latticePt n y + latticePt n s),
    ← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hN]
  refine (Finset.sum_le_card_nsmul _ _ _ fun s _ ↦ hone s).trans_eq ?_
  rw [nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ hS]

/-- A point of the cell of scale `n` with centre `x` has the same ancestors as `x`. -/
theorem cellOf_eq_of_mem_cell {n s : ℤ} (hns : n ≤ s) {v : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ cube (latticePt n v) n) : cellOf s x = cellOf s (latticePt n v) := by
  rw [← gnsplit_cellOf_cellOf hns x, cellOf_eq_of_mem hx]

/-- `x' + □_l ⊆ x + □_{l+1}` for `x' ∈ x + □_l`. -/
theorem cube_subset_cube_succ {x x' : Vec d} {l : ℤ} (h : x' ∈ cube x l) :
    cube x' l ⊆ cube x (l + 1) :=
  (Increments.cube_subset_of_mem_cell le_rfl (mem_cube_iff_norm_sub_lt.2
    (norm_sub_rev x x' ▸ mem_cube_iff_norm_sub_lt.1 h))).1

/-- The centre of a cell of scale `n` of a lattice cube of a larger scale is a lattice point. -/
theorem latticePt_cellOf_centre {n k : ℤ} (hnk : n ≤ k) (z y : Fin d → ℤ) :
    latticePt n (cellOf n (latticePt k z + latticePt n y)) = latticePt k z + latticePt n y := by
  rw [gnsplit_latticePt_cellOf_add hnk, gnsplit_cellOf_latticePt]

end ScalarMultifractal.WeightedRecursion
