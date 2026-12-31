module

public import QuenchedIntermittency.Lower.Cells.Far
public import AnomalousScaling.Weighted.Defs.Window
public import IntermittentField.Block.Decoupling.Reindex

/-! # Cells of a cell: the index sets (`05-lower.tex:20`)

`lowCellsOf n s u` is `𝒞_n(K)` for the cell `K = cube (latticePt s u) s`, as the set of indices `z`
with `latticePt n z ∈ K`. For `n ≤ s` it is the translate of `cellIndex d n s` by `3^{s-n} u`; hence it
is finite with the cardinality of `cellIndex d n s`, the sets of two distinct cells are disjoint, and
the average over the cells of a union of cells is the average of the averages over the cells. -/

@[expose] public section

open MeasureTheory Homogenization
open AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `𝒞_n(K)` for the cell `K` of scale `s` and index `u`, as indices of cell centres. -/
def lowCellsOf (n s : ℤ) (u : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {z | latticePt n z ∈ cube (latticePt s u) s}

/-- The cell `y + □_n` of index `z + 3^{s-n} u` is displaced from the cell `K` by `3^n z`. -/
theorem latticePt_add_lowShift {n s : ℤ} (hns : n ≤ s) (z u : Fin d → ℤ) :
    latticePt n (z + IntermittentField.dcScale n s u) = latticePt s u + latticePt n z := by
  rw [IntermittentField.latticePt_add, IntermittentField.latticePt_dcScale hns, add_comm]

/-- `𝒞_n(K)` is the translate of `cellIndex d n s` by `3^{s-n} u`. -/
theorem lowCellsOf_eq_image {n s : ℤ} (hns : n ≤ s) (u : Fin d → ℤ) :
    lowCellsOf n s u = (fun z ↦ z + IntermittentField.dcScale n s u) '' cellIndex d n s := by
  ext x
  have key : -latticePt n (IntermittentField.dcScale n s u) + latticePt n x = latticePt n (x - IntermittentField.dcScale n s u) := by
    ext i
    simp only [latticePt, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  simp only [lowCellsOf, Set.mem_ofPred_eq, Set.mem_image, cellIndex, cube,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, ← IntermittentField.latticePt_dcScale hns u, key]
  constructor
  · intro h
    exact ⟨x - IntermittentField.dcScale n s u, h, sub_add_cancel _ _⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [latticePt] using hz

/-- `𝒞_n(K)` is finite. -/
theorem lowCellsOf_finite {n s : ℤ} (hns : n ≤ s) (u : Fin d → ℤ) : (lowCellsOf n s u).Finite := by
  rw [lowCellsOf_eq_image hns]
  exact (Weighted.finite_cellIndex_window hns).image _

/-- `#𝒞_n(K) = #cellIndex d n s`. -/
theorem lowCellsOf_ncard {n s : ℤ} (hns : n ≤ s) (u : Fin d → ℤ) :
    (lowCellsOf n s u).ncard = (cellIndex d n s).ncard := by
  rw [lowCellsOf_eq_image hns]
  exact Set.ncard_image_of_injective _ (add_left_injective _)

/-- `𝒞_n(K)` is nonempty. -/
theorem lowCellsOf_ncard_pos {n s : ℤ} (hns : n ≤ s) (u : Fin d → ℤ) :
    0 < (lowCellsOf n s u).ncard := by
  rw [lowCellsOf_ncard hns]
  refine (Set.ncard_pos (Weighted.finite_cellIndex_window hns)).2 ⟨0, ?_⟩
  simp only [cellIndex, Set.mem_ofPred_eq]
  have : ((3 : ℝ) ^ n • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by ext; simp
  rw [this, mem_openCubeSet_originCube_iff]
  intro i
  have : (0 : ℝ) < (3 : ℝ) ^ s := zpow_pos three_pos _
  simp only [Pi.zero_apply]
  constructor <;> linarith only [this]

/-- Distinct cells of the same scale have disjoint sets `𝒞_n`. -/
theorem lowCellsOf_disjoint (n s : ℤ) {u u' : Fin d → ℤ} (h : u ≠ u') :
    Disjoint (lowCellsOf n s u) (lowCellsOf n s u') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  apply h
  ext i
  simp only [lowCellsOf, Set.mem_ofPred_eq, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_openCubeSet_originCube_iff] at hz hz'
  have h1 := hz i
  have h2 := hz' i
  simp only [latticePt, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  have h3 : (0 : ℝ) < (3 : ℝ) ^ s := zpow_pos three_pos _
  have h4 : |((u i : ℤ) : ℝ) - u' i| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h5 := abs_lt.1 (show |u i - u' i| < 1 by exact_mod_cast h4)
  lia

/-- The average over the cells of a finite union of cells is the average of the averages over the
cells of the pieces. -/
theorem lowCellsOf_avg {n s : ℤ} (hns : n ≤ s) {far : Set (Fin d → ℤ)} (hfar : far.Finite)
    (F : (Fin d → ℤ) → ℝ) :
    (∑ᶠ z ∈ ⋃ u ∈ far, lowCellsOf n s u, F z) / (⋃ u ∈ far, lowCellsOf n s u).ncard =
      (∑ᶠ u ∈ far, (∑ᶠ z ∈ lowCellsOf n s u, F z) / (lowCellsOf n s u).ncard) / far.ncard := by
  have hdis : far.PairwiseDisjoint (lowCellsOf n s) := fun u _ u' _ h ↦ lowCellsOf_disjoint n s h
  have hfin : ∀ u ∈ far, (lowCellsOf n s u).Finite := fun u _ ↦ lowCellsOf_finite hns u
  have hsum : ∀ G : (Fin d → ℤ) → ℝ, ∑ᶠ z ∈ ⋃ u ∈ far, lowCellsOf n s u, G z =
      ∑ᶠ u ∈ far, ∑ᶠ z ∈ lowCellsOf n s u, G z := fun G ↦ finsum_mem_biUnion hdis hfar hfin
  have hone : ∀ T : Set (Fin d → ℤ), T.Finite → ∑ᶠ z ∈ T, (1 : ℝ) = T.ncard := fun T hT ↦ by
    rw [finsum_mem_eq_finite_toFinset_sum _ hT]
    simp [Set.ncard_eq_toFinset_card _ hT]
  have hU : (⋃ u ∈ far, lowCellsOf n s u).Finite := hfar.biUnion hfin
  have hc : ((⋃ u ∈ far, lowCellsOf n s u).ncard : ℝ) = far.ncard * (cellIndex d n s).ncard := by
    rw [← hone _ hU, hsum]
    have : ∀ u ∈ far, ∑ᶠ z ∈ lowCellsOf n s u, (1 : ℝ) = (cellIndex d n s).ncard := fun u hu ↦ by
      rw [hone _ (hfin u hu), lowCellsOf_ncard hns]
    rw [finsum_mem_congr rfl this, finsum_mem_eq_finite_toFinset_sum _ hfar]
    simp [Set.ncard_eq_toFinset_card _ hfar]
  rw [hsum, hc]
  have h2 : ∀ u ∈ far, (∑ᶠ z ∈ lowCellsOf n s u, F z) / (lowCellsOf n s u).ncard =
      (∑ᶠ z ∈ lowCellsOf n s u, F z) / (cellIndex d n s).ncard := fun u _ ↦ by
    rw [lowCellsOf_ncard hns]
  rw [finsum_mem_congr rfl h2, finsum_mem_eq_finite_toFinset_sum _ hfar,
    finsum_mem_eq_finite_toFinset_sum _ hfar, ← Finset.sum_div, div_div, mul_comm]

end QuenchedIntermittency
