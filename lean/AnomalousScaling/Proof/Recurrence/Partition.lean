module

public import AnomalousScaling.Proof.Recurrence.Cells
public import AnomalousScaling.Frozen.Defs.sideCube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Frozen.sub_mem_cellIndex
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The intermediate child in the cell partition -/

public section

open Homogenization

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

theorem recurrence_childOffset_mem (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    y.1 - i.1.1 ∈ cellIndex d n (L - 2) :=
  sub_mem_cellIndex (by omega) y.2 i.2.2

private noncomputable def pairChildCellEquiv (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) :
    (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) ≃
      subcubeIndex d n (L - 2) (m - 2) × cellIndex d n (L - 2) :=
  (pairCellEquiv hs).trans (blockCellEquiv (by omega) (by omega)).symm

private theorem pairChildCellEquiv_apply (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (iy : Σ i : pairIndex d n L' L m, pairCells d n L' i.1) :
    pairChildCellEquiv hs iy = (⟨iy.1.1.1, iy.1.2.1⟩, ⟨iy.2.1 - iy.1.1.1, recurrence_childOffset_mem hs iy.1 iy.2⟩) := by
  let e := blockCellEquiv (d := d) (n := n) (k := L - 2) (l := m - 2)
    (by omega) (by omega)
  apply e.injective
  change e (e.symm (pairCellEquiv hs iy)) = e _
  rw [e.apply_symm_apply]
  apply Subtype.ext
  rw [pairCellEquiv_apply_val, blockCellEquiv_apply_val]
  exact (add_sub_cancel _ _).symm

/-- Average first over each child's cells, then over the children of the parent. -/
theorem recurrence_pairCellAvg_child (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (f : subcubeIndex d n (L - 2) (m - 2) → cellIndex d n (L - 2) → ℝ) :
    pairCellAvg (fun i y ↦ f ⟨i.1.1, i.2.1⟩ ⟨y.1 - i.1.1, recurrence_childOffset_mem hs i y⟩) =
      cellAvg _ (fun z ↦ cellAvg _ (f z)) := by
  classical
  let : Fintype (cellIndex d n (L - 2)) := (finite_cellIndex d n (L - 2)).fintype
  let : Fintype (subcubeIndex d n (L - 2) (m - 2)) :=
    ((finite_cellIndex d n (m - 2)).subset fun _ hz ↦ hz.2).fintype
  let : Fintype (pairIndex d n L' L m) := @Fintype.ofFinite _ (finite_pairIndex d n L' L m)
  let (i : pairIndex d n L' L m) : Fintype (pairCells d n L' i.1) :=
    @Fintype.ofFinite _ (finite_pairCells i.1)
  have hf : (fun i y ↦ f (pairChildCellEquiv hs ⟨i, y⟩).1 (pairChildCellEquiv hs ⟨i, y⟩).2) =
      fun i y ↦ f ⟨i.1.1, i.2.1⟩ ⟨y.1 - i.1.1, recurrence_childOffset_mem hs i y⟩ := by
    funext i y
    exact congrArg (fun z ↦ f z.1 z.2) (pairChildCellEquiv_apply hs ⟨i, y⟩)
  rw [← hf]
  simp only [pairCellAvg, cellAvg, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card, ← Fintype.sum_sigma', ← Finset.sum_div, div_div]
  rw [← Nat.cast_sum, ← Fintype.card_sigma, Fintype.card_congr (pairChildCellEquiv hs),
    Fintype.card_prod, Nat.cast_mul, mul_comm]
  congr 1
  calc
    _ = ∑ z : subcubeIndex d n (L - 2) (m - 2) × cellIndex d n (L - 2), f z.1 z.2 :=
      (pairChildCellEquiv hs).sum_comp (fun z ↦ f z.1 z.2)
    _ = _ := ((Equiv.sigmaEquivProd _ _).sum_comp (fun z ↦ f z.1 z.2)).symm

/-- The fresh-field averaging cube in a child is admissible in Theorem 3.7. -/
theorem recurrence_child_freshCube (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) :
    sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2)) = cube (latticePt n i.1.1) (L - 2) ∧
    cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n 0) (m - 2) := by
  constructor
  · ext y
    rw [mem_cube_iff_norm_sub_lt, pi_norm_lt_iff (by positivity)]
    simp only [sideCube, Set.mem_ofPred, Real.norm_eq_abs, Pi.sub_apply]
  · have hdiv := i.2.1.1
    choose z hz using hdiv
    have hn : n ≤ L - 2 := by omega
    have hscale : (3 : ℝ) ^ (L - 2) = (3 : ℝ) ^ n * (3 : ℝ) ^ (L - 2 - n).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hn),
        ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1
      omega
    have he : latticePt n i.1.1 = (3 : ℝ) ^ (L - 2) • fun j ↦ (z j : ℝ) := by
      funext j
      simp only [latticePt, Pi.smul_apply, smul_eq_mul, hz j, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, hscale, mul_assoc]
    have hz' : z ∈ cellIndex d (L - 2) (m - 2) := by
      change (3 : ℝ) ^ (L - 2) • (fun j ↦ (z j : ℝ)) ∈ openCubeSet (originCube d (m - 2))
      rw [← he]
      exact i.2.1.2
    have hzero : latticePt n (0 : Fin d → ℤ) = 0 := by
      ext j
      simp [latticePt]
    rw [hzero, he]
    simpa only [zero_add] using cube_add_cell_subset (0 : Vec d) (by omega : L - 2 ≤ m - 2) hz'

end AnomalousScaling.Proof
