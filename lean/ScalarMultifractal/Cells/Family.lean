module

public import ScalarMultifractal.Frozen.Defs.cubeCells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Proof.Recurrence.Cells
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Dissipation.Moments.Osc.Ancestors
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Inviscid.Cells.Struct

/-! # The cell families `𝒞_n(V)` (Section 2)

Source: `sections/01-setting.tex:7, 24-28`. The cells of scale `n` of the lattice cube
`V = 3^k z + □_k` are the lattice cubes of scale `n` contained in `V`; they are pairwise disjoint,
there are `3^{d(k-n)}` of them, the cells of `V` are the cells of its cells of an intermediate
scale, and the dilation by `3^m` maps cells to cells. Sums over the family are sums over AZ's
index set `cellIndex`. -/

public section

open Homogenization AnomalousScaling IntermittentField
open scoped Pointwise

namespace ScalarMultifractal.Cells

variable {d : ℕ}

/-- Membership in `𝒞_n(V)`, by the index of the cell. -/
theorem mem_cubeCells {z : Fin d → ℤ} {k n : ℤ} {h : n ≤ k} {Q : Set (Vec d)} :
    Q ∈ cubeCells z k n h ↔
      ∃ y ∈ cellIndex d n k, cube (latticePt k z + latticePt n y) n = Q := by
  simp [cubeCells]

/-- A lattice cube contains its centre. -/
theorem latticePt_mem_cube (n : ℤ) (y : Fin d → ℤ) : latticePt n y ∈ cube (latticePt n y) n := by
  rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
  positivity

/-- A lattice cube determines its index. -/
theorem cube_latticePt_injective (n : ℤ) :
    Function.Injective fun y : Fin d → ℤ ↦ cube (latticePt n y) n := by
  intro y y' h
  have h' : latticePt n y ∈ cube (latticePt n y') n := by
    simpa only [← h] using latticePt_mem_cube n y
  exact (cellOf_eq_of_mem (latticePt_mem_cube n y)).symm.trans (cellOf_eq_of_mem h')

/-- The lattice point `3^k z + 3^n y` in the lattice of the finer scale `n`. -/
theorem latticePt_add_latticePt {n k : ℤ} (h : n ≤ k) (z y : Fin d → ℤ) :
    latticePt k z + latticePt n y =
      latticePt n ((fun i ↦ (3 : ℤ) ^ (k - n).toNat * z i) + y) := by
  rw [latticePt_add, osc_latticePt_scale h]

/-- **The cells of `V` are the lattice cubes of scale `n` contained in `V`.** -/
theorem mem_cubeCells_iff_subset {z : Fin d → ℤ} {k n : ℤ} {h : n ≤ k} {Q : Set (Vec d)} :
    Q ∈ cubeCells z k n h ↔
      ∃ w, cube (latticePt n w) n = Q ∧ Q ⊆ cube (latticePt k z) k := by
  rw [mem_cubeCells]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, by rw [← latticePt_add_latticePt h], (cube_cellPartition h (latticePt k z)).2.1 y hy⟩
  · rintro ⟨w, rfl, hw⟩
    have e : latticePt n w =
        latticePt k z + latticePt n (w - fun i ↦ (3 : ℤ) ^ (k - n).toNat * z i) := by
      rw [latticePt_add_latticePt h, add_sub_cancel]
    have hc := hw (latticePt_mem_cube n w)
    rw [e] at hc
    exact ⟨_, TwoLevel.two_window_grid_centre_mem_iff.1 hc, by rw [← e]⟩

/-- The cells of `V` lie in `V`. -/
theorem subset_of_mem_cubeCells {z : Fin d → ℤ} {k n : ℤ} {h : n ≤ k} {Q : Set (Vec d)}
    (hQ : Q ∈ cubeCells z k n h) : Q ⊆ cube (latticePt k z) k :=
  let ⟨_, _, hw⟩ := mem_cubeCells_iff_subset.1 hQ
  hw

/-- A sum over the cells is a sum over their indices. -/
theorem sum_cubeCells {R : Type*} [AddCommMonoid R] (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k)
    (f : Set (Vec d) → R) :
    ∑ Q ∈ cubeCells z k n h, f Q =
      ∑ y ∈ (finite_cellIndex d n k).toFinset, f (cube (latticePt k z + latticePt n y) n) := by
  classical
  refine Finset.sum_image fun y _ y' _ e ↦ ?_
  simp only [latticePt_add_latticePt h] at e
  exact add_left_cancel (cube_latticePt_injective n e)

/-- `𝒞_n(V)` has `3^{d(k-n)}` cells. -/
theorem card_cubeCells (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) :
    (cubeCells z k n h).card = 3 ^ (d * (k - n).toNat) := by
  rw [Finset.card_eq_sum_ones, sum_cubeCells, ← Finset.card_eq_sum_ones,
    ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d n k), TwoLevel.ncard_cellIndex_eq_pow h]

/-- The cells of one scale are pairwise disjoint. -/
theorem pairwiseDisjoint_cubeCells (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) :
    (cubeCells z k n h : Set (Set (Vec d))).PairwiseDisjoint id := by
  intro Q hQ Q' hQ' hne
  obtain ⟨y, hy, rfl⟩ := mem_cubeCells.1 hQ
  obtain ⟨y', hy', rfl⟩ := mem_cubeCells.1 hQ'
  exact (cube_cellPartition h (latticePt k z)).1 hy hy' fun e ↦ hne (by rw [e])

/-- **The cells of `V` are the cells of the cells of `V`** of an intermediate scale `j`; the cell of
index `y` of scale `j` of `3^k z + □_k` is `3^j w + □_j` with `w = 3^{k-j} z + y`. -/
theorem sum_cubeCells_nested {R : Type*} [AddCommMonoid R] (z : Fin d → ℤ) {k j n : ℤ}
    (hj : j ≤ k) (hn : n ≤ j) (f : Set (Vec d) → R) :
    ∑ Q ∈ cubeCells z k n (hn.trans hj), f Q =
      ∑ y ∈ (finite_cellIndex d j k).toFinset,
        ∑ Q ∈ cubeCells ((fun i ↦ (3 : ℤ) ^ (k - j).toNat * z i) + y) j n hn, f Q := by
  classical
  have := (finite_cellIndex d j k).fintype
  have := (finite_cellIndex d n j).fintype
  have := (finite_cellIndex d n k).fintype
  let e : cellIndex d j k × cellIndex d n j ≃ cellIndex d n k :=
    ((osc_coarseEquiv hn).prodCongr (Equiv.refl _)).trans (Proof.blockCellEquiv hn hj)
  have he (p : cellIndex d j k × cellIndex d n j) :
      latticePt n (e p).1 = latticePt j p.1.1 + latticePt n p.2.1 := by
    rw [latticePt_add_latticePt hn]
    simp only [e, Equiv.trans_apply, Proof.blockCellEquiv_apply_val]
    rfl
  have hs {a b : ℤ} (g : (Fin d → ℤ) → R) [Fintype (cellIndex d a b)] :
      ∑ y ∈ (finite_cellIndex d a b).toFinset, g y = ∑ y : cellIndex d a b, g y :=
    Finset.sum_subtype _ (fun _ ↦ Set.Finite.mem_toFinset _) g
  simp only [sum_cubeCells, hs, ← latticePt_add_latticePt hj, ← e.sum_comp, he, add_assoc,
    Fintype.sum_prod_type]

/-- The cells of a lattice cube contained in `V` are cells of `V`. -/
theorem cubeCells_subset {z w : Fin d → ℤ} {k j n : ℤ} (hj : j ≤ k) (hn : n ≤ j)
    (hw : cube (latticePt j w) j ⊆ cube (latticePt k z) k) :
    cubeCells w j n hn ⊆ cubeCells z k n (hn.trans hj) := by
  intro Q hQ
  obtain ⟨v, rfl, hv⟩ := mem_cubeCells_iff_subset.1 hQ
  exact mem_cubeCells_iff_subset.2 ⟨v, rfl, hv.trans hw⟩

/-- Every cell of `V` has an ancestor of each intermediate scale. -/
theorem exists_parent_of_mem_cubeCells {z : Fin d → ℤ} {k j n : ℤ} (hj : j ≤ k) (hn : n ≤ j)
    {Q : Set (Vec d)} (hQ : Q ∈ cubeCells z k n (hn.trans hj)) :
    ∃ w, cube (latticePt j w) j ∈ cubeCells z k j hj ∧ Q ∈ cubeCells w j n hn := by
  classical
  have h := sum_cubeCells_nested z hj hn fun P ↦ if P = Q then 1 else 0
  rw [Finset.sum_ite_eq' _ Q, ite_eq_left hQ] at h
  obtain ⟨y, hy, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
  rw [Finset.sum_ite_eq'] at hy'
  refine ⟨_, ?_, of_not_not fun hc ↦ hy' (ite_eq_right hc)⟩
  exact mem_cubeCells.2 ⟨y, (Set.Finite.mem_toFinset _).1 hy, by rw [latticePt_add_latticePt hj]⟩

/-- **Dilation**: the cells of scale `n + m` of `3^{k+m} z + □_{k+m}` are `3^m Q`, `Q` a cell of
scale `n` of `3^k z + □_k`. -/
theorem sum_cubeCells_dilate {R : Type*} [AddCommMonoid R] (z : Fin d → ℤ) (k n m : ℤ)
    (h : n ≤ k) (f : Set (Vec d) → R) :
    ∑ Q ∈ cubeCells z (k + m) (n + m) (by omega), f Q =
      ∑ Q ∈ cubeCells z k n h, f ((3 : ℝ) ^ m • Q) := by
  have hl (a : ℤ) (y : Fin d → ℤ) : latticePt (a + m) y = (3 : ℝ) ^ m • latticePt a y := by
    rw [latticePt, latticePt, smul_smul, ← zpow_add₀ three_ne_zero, add_comm]
  have hi : cellIndex d (n + m) (k + m) = cellIndex d n k := by
    ext y
    have e (a b : ℤ) : y ∈ cellIndex d a b ↔ latticePt a y ∈ cube (0 : Vec d) b := by
      rw [← TwoLevel.two_window_grid_centre_mem_iff (z := 0), zero_add]; rfl
    rw [e, e, hl, ← Set.smul_mem_smul_set_iff₀ (zpow_ne_zero m (three_ne_zero (α := ℝ)))
        (cube 0 k), ivcells_smul_cube, smul_zero]
  simp only [sum_cubeCells, hl, hi, ivcells_smul_cube, smul_add]

end ScalarMultifractal.Cells
