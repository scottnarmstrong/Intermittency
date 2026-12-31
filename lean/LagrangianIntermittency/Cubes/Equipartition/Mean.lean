module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import IntermittentField.Equipartition.Dirichlet
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.FaceGeometry
import LagrangianIntermittency.Peclet.Lower.Moment

/-! # The first two relations of `03-cubes.tex:29-31`: the cell averages of `∇u_m[ξ]`

`∇(u - ℓ_ξ)` has mean zero on `□_m`, so the mean gradients `v_P` of the cells `P` of scale `n ≤ m`
average to `ξ` and `avg_P |v_P|² = 1 + avg_P |v_P - ξ|²` for a unit vector `ξ`. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The cell average over a finite index set is the finite average. -/
theorem liequi_cellAvg_eq_sum {s : Set (Fin d → ℤ)} [Fintype s] (f : s → ℝ) :
    cellAvg s f = (∑ y, f y) / Fintype.card s := by
  rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

/-- The mean gradients of the cells of scale `n` of `□_m` sum to `N ξ`. -/
theorem liequi_sum_mean_grad [NeZero d] (M : ABKModel d) {n m : ℤ} (hnm : n ≤ m)
    [Fintype (cellIndex d n m)] (ω : ℤ → ShellField d) (ξ : Vec d) (i : Fin d) :
    ∑ y : cellIndex d n m, volumeAverageVec (cube (latticePt n y) n) (solutionGrad (cube 0 m)
      (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) i =
      Fintype.card (cellIndex d n m) * ξ i := by
  set G := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
  have hint : IntegrableOn (fun x ↦ G x i) (cube 0 m) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).integrable_comp
      (Peclet.lipec_integrableOn_solutionGrad M.nu_pos m ω ξ (le_refl m))
  have h1 := congrFun (equi_dirichlet_grad_mean M m ω ξ) i
  have h2 := volumeAverage_cube_eq_cellAvg hnm (0 : Vec d) hint
  rw [liequi_cellAvg_eq_sum] at h2
  simp only [zero_add] at h2
  change volumeAverage (cube 0 m) (fun x ↦ G x i) = ξ i at h1
  rw [h1] at h2
  by_cases hN : Fintype.card (cellIndex d n m) = 0
  · have : IsEmpty (cellIndex d n m) := Fintype.card_eq_zero_iff.1 hN
    simp
  · have hN' : (Fintype.card (cellIndex d n m) : ℝ) ≠ 0 := by exact_mod_cast hN
    rw [eq_div_iff hN'] at h2
    rw [mul_comm]
    exact h2.symm

/-- `avg_P |v_P|² = 1 + avg_P |v_P - ξ|²` when `avg_P v_P = ξ` and `|ξ| = 1`. -/
theorem liequi_sum_vecNormSq {ι : Type*} [Fintype ι] (v : ι → Vec d) (ξ : Vec d)
    (hξ : vecNormSq ξ = 1) (hv : ∀ i, ∑ y, v y i = Fintype.card ι * ξ i) :
    ∑ y, vecNormSq (v y) = Fintype.card ι + ∑ y, vecNormSq (v y - ξ) := by
  have h1 : ∀ y, vecNormSq (v y - ξ) = vecNormSq (v y) - 2 * vecDot (v y) ξ + vecNormSq ξ := by
    intro y
    simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ y, vecDot (v y) ξ = Fintype.card ι * vecNormSq ξ := by
    simp only [vecDot, vecNormSq]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hv i]; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hξ]
  ring

/-- `| |v|² - 1 | ≤ 2 |v - ξ| + |v - ξ|²` for a unit vector `ξ`. -/
theorem liequi_abs_vecNormSq_sub_one_le (v ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) :
    |vecNormSq v - 1| ≤ 2 * Real.sqrt (vecNormSq (v - ξ)) + vecNormSq (v - ξ) := by
  have hξ1 : vecNormSq ξ = 1 := by
    rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, hξ]; norm_num
  have h1 : vecNormSq v - 1 = vecNormSq (v - ξ) + 2 * vecDot (v - ξ) ξ := by
    rw [← hξ1]
    simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : |vecDot (v - ξ) ξ| ≤ Real.sqrt (vecNormSq (v - ξ)) := by
    refine (Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans ?_
    rw [hξ, mul_one, ← Book.Ch02.vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (Book.Ch02.vecNorm_nonneg _)]
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (vecNormSq_nonneg _), abs_mul, abs_two]
  linarith

end LagrangianIntermittency
