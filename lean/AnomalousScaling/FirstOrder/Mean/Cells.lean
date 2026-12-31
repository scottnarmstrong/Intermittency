module

public import AnomalousScaling.Frozen.Defs.remainderW
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.innerMatrix
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Frozen.eq_innerMatrix_iff
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Proof.Recurrence.Partition
import AnomalousScaling.TwoLevel.Window.Objects

/-! # Averaging the cell identity

The two nested lattice partitions in the proof of AZ Theorem 3.15 (13:511).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Proof AnomalousScaling.TwoLevel
open scoped Matrix.Norms.Elementwise Pointwise

namespace AnomalousScaling.FirstOrder

/-- Translating the inner matrix is equivalent to translating the environment. -/
theorem innerMatrix_envPull_translate {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (l : ℤ) (x : Vec d) (ω : ℤ → ShellField d) :
    innerMatrix hν l x ω = innerMatrix hν l 0 (envPull 1 x ω) := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone (ξ : Vec d) : matVecMul (1 : Mat d) ξ = ξ := Matrix.one_mulVec ξ
  have htr : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have hpre : cube (0 : Vec d) l = (fun q ↦ matVecMul 1 (q + x)) ⁻¹' cube x l := by
    simpa only [compare_rotCube_one, add_zero] using
      (preimage_rigid_rotCube h1 x (0 : Vec d) l).symm
  have himg : (fun q ↦ matVecMul 1 (q + x)) '' cube 0 (l - 2) = cube x (l - 2) := by
    simp only [hone, cube, zero_vadd, ← Set.image_vadd, vadd_eq_add]
    exact Set.image_congr fun w _ ↦ add_comm _ _
  have eq := rigidPull_coeffField h1 x ν l ω
  apply Matrix.mulVec_injective
  funext ξ
  change matVecMul (innerMatrix hν l x ω) ξ = matVecMul (innerMatrix hν l 0 _) ξ
  rw [(eq_innerMatrix_iff hν l x ω _).1 rfl ξ,
    (eq_innerMatrix_iff hν l 0 _ _).1 rfl ξ, cubeAverage, cubeAverage]
  have hsol := volumeAverageVec_solutionGrad_rigidPull h1 x
    (compare_rotCube_one x l ▸ isOpenBoundedConvexDomain_rotCube h1 x l)
    (isOpenBoundedConvexDomain_cube_zero l) hpre (cube_isDomain _ l) (cube_isDomain _ l)
    (coeffField_isUniformlyElliptic hν l ω (cube_isDomain _ l).2.1)
    (by rw [eq]; exact coeffField_isUniformlyElliptic hν l (envPull 1 x ω) (cube_isDomain _ l).2.1)
    ξ (cube_sub_two_subset 0 l)
  have he (a : CoeffField d) (ha : IsUniformlyElliptic (cube 0 l) a)
      (heq : a = coeffField ν l (envPull 1 x ω)) :
      solutionGrad (cube 0 l) (cube_isDomain 0 l) a ha ξ 0 =
        solutionGrad (cube 0 l) (cube_isDomain 0 l) (coeffField ν l (envPull 1 x ω))
          (coeffField_isUniformlyElliptic hν l (envPull 1 x ω) (cube_isDomain _ l).2.1) ξ 0 := by
    subst a
    rfl
  rw [himg, htr, hone, hone, he _ _ eq] at hsol
  exact hsol

private theorem mean_cellMatrix_offset {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) (z : Fin d → ℤ) (y : cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    cellMatrix hν hl (z := z) (z' := z + y.1) (by simpa only [add_sub_cancel_left] using y.2) ω =
      cellMatrix hν hl (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2)
        (envPull 1 (latticePt n z) ω) :=
  cellMatrix_translate hν hl z (by simpa only [sub_zero] using y.2) (by simpa only [add_sub_cancel_left] using y.2) ω

/-- Averaging over the fine cells of an inner cube gives the inner matrix at its centre. -/
theorem cellAvg_cellMatrix_eq_innerMatrix {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) (z : Fin d → ℤ) (ω : ℤ → ShellField d) (a b : Fin d) :
    cellAvg (cellIndex d n (l - 2))
        (fun y ↦ cellMatrix hν hl (z := z) (z' := z + y.1) (by simpa only [add_sub_cancel_left] using y.2) ω a b) =
      innerMatrix hν l (latticePt n z) ω a b := by
  classical
  let : Fintype (cellIndex d n (l - 2)) := (finite_cellIndex d n (l - 2)).fintype
  simp_rw [mean_cellMatrix_offset hν hl z]
  rw [innerMatrix_envPull_translate hν]
  rw [cellAvg, finsum_eq_sum_of_fintype]
  exact (Fresh.innerMatrix_eq_cell_sum hν hl _ a b).symm

private theorem mean_cellAvg_mat_mul {d : ℕ} {ι : Set (Fin d → ℤ)} [Fintype ι]
    (F : ι → Mat d) (A : Mat d) (a b : Fin d) :
    cellAvg ι (fun y ↦ (F y * A) a b) = ∑ c, cellAvg ι (fun y ↦ F y a c) * A c b := by
  simp only [cellAvg, finsum_eq_sum_of_fintype, Matrix.mul_apply]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_mul]
  ring

variable {d : ℕ} [NeZero d] {n L' L m : ℤ}

/-- The apparent two-level parent cell average is the average over the whole parent inner cube. -/
theorem pairCellAvg_parent_entry (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ω : ℤ → ShellField d) (a b : Fin d) :
    pairCellAvg (fun i y ↦ parentCell M hs (i := i) y ω a b) = innerMatrix M.nu_pos m 0 ω a b := by
  let f (z : cellIndex d n (m - 2)) := cellMatrix M.nu_pos (by omega : n + 2 ≤ m)
    (z := 0) (z' := (0 : Fin d → ℤ) + z.1) (by simp only [add_sub_cancel_left]; exact z.2) ω a b
  have he (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      parentCell M hs y ω a b = f (pairCellEquiv hs ⟨i, y⟩) := by
    have hv : (pairCellEquiv hs ⟨i, y⟩).1 = y.1 := pairCellEquiv_apply_val hs ⟨i, y⟩
    let obs (z : {z : Fin d → ℤ // z - 0 ∈ cellIndex d n (m - 2)}) :=
      cellMatrix M.nu_pos (by omega : n + 2 ≤ m) z.2 ω a b
    change obs ⟨y.1, by simpa only [sub_zero, ← hv] using (pairCellEquiv hs ⟨i, y⟩).2⟩ =
      obs ⟨0 + (pairCellEquiv hs ⟨i, y⟩).1, by
        simpa only [add_sub_cancel_left] using (pairCellEquiv hs ⟨i, y⟩).2⟩
    exact congrArg obs (Subtype.ext ((zero_add _).trans hv).symm)
  simp_rw [he]
  rw [pairCellAvg_reindex hs f]
  exact (cellAvg_cellMatrix_eq_innerMatrix M.nu_pos (by omega) 0 ω a b).trans
    (congrArg (fun x ↦ innerMatrix M.nu_pos m x ω a b) (latticePt_zero n))

/-- The child term can be averaged first within each child, since the fresh matrix depends
only on the child centre. -/
theorem pairCellAvg_child_entry (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ω : ℤ → ShellField d) (a b : Fin d) :
    (pairCellAvg fun i y ↦ (childCell M hs y ω * (1 + blockFresh M hs i ω)) a b) =
      cellAvg (subcubeIndex d n (L - 2) (m - 2)) (fun z ↦
        (innerMatrix M.nu_pos L (latticePt n z.1) ω *
          (1 + freshMatrix M (latticePt n 0) m (m - L).toNat _ (subcube_subset_cube (x := 0) (v := z.1)
            (by omega : L - 2 ≤ L) hs.2.2 (by simpa only [sub_zero] using z.2)) ω)) a b) := by
  classical
  let : Fintype (cellIndex d n (L - 2)) := (finite_cellIndex d n (L - 2)).fintype
  let T (z : subcubeIndex d n (L - 2) (m - 2)) := (1 : Mat d) +
    freshMatrix M (latticePt n 0) m (m - L).toNat _ (subcube_subset_cube (x := 0) (v := z.1)
      (by omega : L - 2 ≤ L) hs.2.2 (by simpa only [sub_zero] using z.2)) ω
  let Q (z : subcubeIndex d n (L - 2) (m - 2)) (v : cellIndex d n (L - 2)) :=
    cellMatrix M.nu_pos (by omega : n + 2 ≤ L) (z := z.1) (z' := z.1 + v.1)
      (by simpa only [add_sub_cancel_left] using v.2) ω
  have he (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      (childCell M hs y ω * (1 + blockFresh M hs i ω)) a b =
        (Q ⟨i.1.1, i.2.1⟩ ⟨y.1 - i.1.1, recurrence_childOffset_mem hs i y⟩ *
          T ⟨i.1.1, i.2.1⟩) a b := by
    have hQ : childCell M hs y ω = Q ⟨i.1.1, i.2.1⟩ ⟨y.1 - i.1.1, recurrence_childOffset_mem hs i y⟩ := by
      let F (z : {z : Fin d → ℤ // z - i.1.1 ∈ cellIndex d n (L - 2)}) :=
        cellMatrix M.nu_pos (by omega : n + 2 ≤ L) z.2 ω
      change F ⟨y.1, recurrence_childOffset_mem hs i y⟩ =
        F ⟨i.1.1 + (y.1 - i.1.1), by
          simpa only [add_sub_cancel_left] using recurrence_childOffset_mem hs i y⟩
      exact congrArg F (Subtype.ext (add_sub_cancel _ _).symm)
    rw [hQ]
    rfl
  simp_rw [he]
  rw [recurrence_pairCellAvg_child hs (fun z v ↦ (Q z v * T z) a b)]
  congr 1
  funext z
  rw [mean_cellAvg_mat_mul]
  simp only [Q, cellAvg_cellMatrix_eq_innerMatrix M.nu_pos]
  rfl

/-- The fine-cell average of the grandchild product is the inner-matrix product. -/
theorem cellAvg_grand_entry (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (a b : Fin d) :
    (cellAvg _ (fun y : pairCells d n L' i.1 ↦ (grandCell M hs y ω * coarseSlope M hs i ω) a b)) =
      (innerMatrix M.nu_pos L' (latticePt n i.1.2) ω * coarseSlope M hs i ω) a b := by
  classical
  let e := pairCellOffsetEquiv (d := d) (n := n) (L' := L') i.1
  let : Fintype (cellIndex d n (L' - 2)) := (finite_cellIndex d n (L' - 2)).fintype
  let : Fintype (pairCells d n L' i.1) := Fintype.ofEquiv _ e.symm
  let F (v : cellIndex d n (L' - 2)) :=
    cellMatrix M.nu_pos hs.1 (z := i.1.2) (z' := i.1.2 + v.1)
      (by simpa only [add_sub_cancel_left] using v.2) ω
  have he (y : pairCells d n L' i.1) : grandCell M hs y ω = F (e y) := by
    let G (z : pairCells d n L' i.1) := cellMatrix M.nu_pos hs.1 z.2 ω
    change G y = G ⟨i.1.2 + (y.1 - i.1.2), by simpa only [add_sub_cancel] using y.2⟩
    exact congrArg G (Subtype.ext (add_sub_cancel _ _).symm)
  simp_rw [he]
  have hsum : (cellAvg _ (fun y : pairCells d n L' i.1 ↦ (F (e y) * coarseSlope M hs i ω) a b)) =
      cellAvg _ (fun v ↦ (F v * coarseSlope M hs i ω) a b) := by
    rw [cellAvg, cellAvg, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_congr e]
    exact congrArg (· / _) (e.sum_comp fun v ↦ (F v * coarseSlope M hs i ω) a b)
  rw [hsum, mean_cellAvg_mat_mul]
  simp only [F, cellAvg_cellMatrix_eq_innerMatrix M.nu_pos, Matrix.mul_apply]

end AnomalousScaling.FirstOrder
