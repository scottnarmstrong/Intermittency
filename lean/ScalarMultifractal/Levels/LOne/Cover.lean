module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-!
# Integrals over the triadic cells which meet a set

For a cube `R = x + □_i` and `S ⊆ R`, the triadic subcubes of `R` of scale `n` which meet `S` cover
`S` up to a null set. This file compares the integrals of a nonnegative function over `S` and over
these cells. It serves the `L¹` Caccioppoli inequality (`sections/07-levels.tex:67-79`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace ScalarMultifractal.Levels.LOne

variable {d : ℕ}

open scoped Classical in
/-- The indices of the triadic subcubes of `x + □_i` of scale `n` which meet `S`. -/
noncomputable def meetingCells (x : Vec d) (n i : ℤ) (S : Set (Vec d)) :
    Finset (Fin d → ℤ) :=
  (finite_cellIndex d n i).toFinset.filter fun y ↦ (cube (x + latticePt n y) n ∩ S).Nonempty

theorem mem_meetingCells {x : Vec d} {n i : ℤ} {S : Set (Vec d)} {y : Fin d → ℤ} :
    y ∈ meetingCells x n i S ↔
      y ∈ cellIndex d n i ∧ (cube (x + latticePt n y) n ∩ S).Nonempty := by
  classical
  simp [meetingCells]

/-- There are at most `3^{dN}` cells of relative depth `N`. -/
theorem card_meetingCells_le (x : Vec d) (i : ℤ) (N : ℕ) (S : Set (Vec d)) :
    ((meetingCells x (i - N) i S).card : ℝ) ≤ (3 : ℝ) ^ (d * N) := by
  classical
  have h1 : (meetingCells x (i - N) i S).card ≤ 3 ^ (d * N) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d (i - N) i),
      TwoLevel.ncard_cellIndex_eq_pow (by lia)]
    simp
  exact_mod_cast h1

private theorem pairwise_disjoint_cells {n i : ℤ} (hn : n ≤ i) (x : Vec d) (S : Set (Vec d)) :
    (↑(meetingCells x n i S) : Set (Fin d → ℤ)).PairwiseDisjoint
      fun y ↦ cube (x + latticePt n y) n :=
  (cube_cellPartition hn x).1.subset fun _ hy ↦ (mem_meetingCells.1 hy).1

/-- The integral over `S` is at most the sum over the cells which meet `S`. -/
theorem setIntegral_le_sum_meetingCells {x : Vec d} {n i : ℤ} (hn : n ≤ i) {S : Set (Vec d)}
    (hS : S ⊆ cube x i) {f : Vec d → ℝ} (hf : IntegrableOn f (cube x i)) (h0 : ∀ p, 0 ≤ f p) :
    ∫ p in S, f p ≤ ∑ y ∈ meetingCells x n i S, ∫ p in cube (x + latticePt n y) n, f p := by
  obtain ⟨-, hsub, hae⟩ := cube_cellPartition hn x
  have hU : (⋃ y ∈ meetingCells x n i S, cube (x + latticePt n y) n) ⊆ cube x i :=
    Set.iUnion₂_subset fun y hy ↦ hsub y (mem_meetingCells.1 hy).1
  rw [← integral_biUnion_finset _ (fun y _ ↦ measurableSet_cube _ _)
    (pairwise_disjoint_cells hn x S) fun y hy ↦ hf.mono_set (hsub y (mem_meetingCells.1 hy).1)]
  refine setIntegral_mono_set (hf.mono_set hU) (.of_forall h0) ?_
  filter_upwards [hae] with p hp hpS
  obtain ⟨y, hy, hpy⟩ := Set.mem_iUnion₂.1 (hp.mp (hS hpS))
  exact Set.mem_iUnion₂.2 ⟨y, mem_meetingCells.2 ⟨hy, p, hpy, hpS⟩, hpy⟩

/-- The sum over the cells which meet `S` is at most the integral over any set which contains
them. -/
theorem sum_meetingCells_le_setIntegral {x : Vec d} {n i : ℤ} (hn : n ≤ i) {S V : Set (Vec d)}
    (hV : ∀ y ∈ meetingCells x n i S, cube (x + latticePt n y) n ⊆ V) {f : Vec d → ℝ}
    (hf : IntegrableOn f V) (h0 : ∀ p, 0 ≤ f p) :
    ∑ y ∈ meetingCells x n i S, ∫ p in cube (x + latticePt n y) n, f p ≤ ∫ p in V, f p := by
  rw [← integral_biUnion_finset _ (fun y _ ↦ measurableSet_cube _ _)
    (pairwise_disjoint_cells hn x S) fun y hy ↦ hf.mono_set (hV y hy)]
  exact setIntegral_mono_set hf (.of_forall h0) (Set.iUnion₂_subset hV).eventuallyLE

end ScalarMultifractal.Levels.LOne
