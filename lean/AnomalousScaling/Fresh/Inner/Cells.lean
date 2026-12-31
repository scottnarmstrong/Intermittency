module

public import AnomalousScaling.Model.Core.Cells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts

/-! # Averaging the cell matrices

Averaging the gradient averages over the lattice cells of the inner cube
recovers the inner matrix of Definition 3.2(b).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped Pointwise

namespace AnomalousScaling.Fresh

variable {d : ℕ}

theorem innerMatrix_eq_cell_sum [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) (ω : ℤ → ShellField d) (i j : Fin d)
    [Fintype (cellIndex d n (l - 2))] :
    innerMatrix hν l 0 ω i j =
      (∑ y : cellIndex d n (l - 2), cellMatrix hν hl (z := 0) (z' := y.1) (by simp) ω i j) /
        Nat.card (cellIndex d n (l - 2)) := by
  have hn : n ≤ l - 2 := by omega
  let f : Vec d → ℝ := fun x ↦ solutionGrad (cube (0 : Vec d) l) (cube_isDomain 0 l)
    (coeffField ν l ω) (coeffField_isUniformlyElliptic hν l ω (cube_isDomain 0 l).2.1)
    (basisVec j) 0 x i
  have hcell (z : cellIndex d n (l - 2)) :
      cellMatrix hν hl (z := 0) (z' := z.1) (by simp) ω i j =
        volumeAverage (cube (0 + (3 : ℝ) ^ n • fun i ↦ (z.1 i : ℝ)) n) f := by
    have hQ := congrFun ((eq_cellMatrix_iff hν hl (z := 0) (z' := z.1) (by simp) ω _).1
      rfl (basisVec j)) i
    have hz : ((3 : ℝ) ^ n • fun j : Fin d ↦ (((0 : Fin d → ℤ) j : ℤ) : ℝ)) = 0 := by
      funext a
      simp
    rw [hz] at hQ
    rw [zero_add]
    simpa [matVecMul, basisVec_apply, AnomalousScaling.cubeAverage, volumeAverageVec, f] using hQ
  have hq : innerMatrix hν l 0 ω i j = volumeAverage (cube 0 (l - 2)) f := by
    have hQ := congrFun ((eq_innerMatrix_iff hν l 0 ω _).1 rfl (basisVec j)) i
    simpa [matVecMul, basisVec_apply, AnomalousScaling.cubeAverage, volumeAverageVec, cube, f] using hQ
  have hf : IntegrableOn f (cube (0 : Vec d) (l - 2)) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
      isFiniteMeasure_restrict.2 (volume_cube_lt_top (0 : Vec d) l).ne
    have hI : IntegrableOn f (cube (0 : Vec d) l) volume := by
      unfold f solutionGrad
      refine (integrable_const _).add ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
        (Lp.memLp _)).integrable one_le_two
    exact hI.mono_set (cube_sub_two_subset (0 : Vec d) l)
  rw [hq, volumeAverage_cube_eq_cellAvg hn 0 hf, cellAvg, finsum_eq_sum_of_fintype]
  simp only [hcell]

theorem cellIndex_self_eq_singleton (d : ℕ) (n : ℤ) :
    cellIndex d n n = {0} := by
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 3) n
  ext z
  simp only [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff, Pi.smul_apply,
    smul_eq_mul, Set.mem_singleton_iff, funext_iff, Pi.zero_apply]
  refine forall_congr' fun i ↦ ?_
  rw [mul_comm _ ((z i : ℤ) : ℝ)]
  simp only [mul_lt_mul_iff_left₀ hp]
  constructor
  · intro h
    have h₁ : (-1 : ℤ) < z i := by exact_mod_cast (show (-1 : ℝ) < (z i : ℝ) by linarith [h.1])
    have h₂ : z i < (1 : ℤ) := by exact_mod_cast (show (z i : ℝ) < 1 by linarith [h.2])
    omega
  · rintro h
    norm_num [h]

end AnomalousScaling.Fresh
