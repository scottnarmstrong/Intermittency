module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import LagrangianIntermittency.Peclet.Faces.Linear
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Inviscid.Cells.Matrix
import IntermittentField.Inviscid.Limit.Linear
import IntermittentField.Exponents.Dimension.Kernel
import LagrangianIntermittency.Floor.Face.Cell
import LagrangianIntermittency.Floor.Face.Formula
import AnomalousScaling.TwoLevel.Defs.Box
import LagrangianIntermittency.Paths.Measurable.Solution
import IntermittentField.Inviscid.Cells.Diff
import IntermittentField.Exponents.Dimension.Cells

/-! # The cell matrix bound from the oscillation on its closed cell

Proposition 3.16(b), `sections/06-floor.tex:215`. -/

public section

open MeasureTheory Set Metric Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- A bound on the oscillation over the closed cell bounds the normalized cell gradient. -/
theorem floorMain_cell_le_of_osc (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m)
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) (ξ : Vec d) (ω : ℤ → ShellField d)
    {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ x ∈ closure (cube (latticePt n y) n), ∀ z ∈ closure (cube (latticePt n y) n),
      continuousSolution M m ξ ω x - continuousSolution M m ξ ω z ≤ B) :
    haveI := neZero_of_model M
    (3 : ℝ) ^ (-(m - n)) *
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ≤
        Real.sqrt d * B / (3 : ℝ) ^ m := by
  have := neZero_of_model M
  let v := continuousSolution M m ξ ω
  let z := latticePt n y
  let R : ℝ := (3 : ℝ) ^ n / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hQ : cube z n ⊆ cube (0 : Vec d) m := by
    rw [Dimension.cube_eq_ball]
    exact ball_subset_closedBall.trans ((liface_closedBall_subset hnm hy).trans
      (compare_cube_mono 0 (by omega)))
  let w (k : Fin d) := continuousSolution M m (Pi.single k 1) ω
  have hentry (i k : Fin d) :
      cubeMatrix M.nu_pos m 0 (cube z n) ω i k =
        ((3 : ℝ) ^ n)⁻¹ * volumeAverage (cube z n) (lifaceFaceDiff (w k) z R i) := by
    obtain ⟨hc, hzero, hae⟩ := Paths.isContinuousRep_continuousSolution M m (Pi.single k 1) ω
    exact ivcells_cubeMatrix_entry (ν := ⟨M.nu, M.nu_pos⟩) hQ i k hc hzero hae
  have hcoord (i : Fin d) : matVecMul (cubeMatrix M.nu_pos m 0 (cube z n) ω) ξ i =
      ((3 : ℝ) ^ n)⁻¹ * volumeAverage (cube z n) (lifaceFaceDiff v z R i) := by
    have hD (k : Fin d) : Continuous (lifaceFaceDiff (w k) z R i) := by
      have hw : Continuous (w k) := (Paths.isContinuousRep_continuousSolution M m (Pi.single k 1) ω).1
      exact (hw.comp (continuous_id.update i continuous_const)).sub
        (hw.comp (continuous_id.update i continuous_const))
    have hI (k : Fin d) : IntegrableOn (fun x ↦ ξ k * lifaceFaceDiff (w k) z R i x) (cube z n) :=
      (((continuous_const.mul (hD k)).continuousOn.integrableOn_compact
        (cube_isDomain z n).2.1.isCompact_closure)).mono_set subset_closure
    have hsum : lifaceFaceDiff v z R i = fun x ↦ ∑ k, ξ k * lifaceFaceDiff (w k) z R i x := by
      funext x
      simp only [lifaceFaceDiff, v, lifaces_cs_sum M m ω ξ, w, mul_sub, Finset.sum_sub_distrib]
    simp only [matVecMul, hentry, hsum, volumeAverage]
    rw [integral_finsetSum _ (fun k _ ↦ hI k), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    ring
  have hnorm : vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube z n) ω) ξ) ≤
      Real.sqrt d * (B / (3 : ℝ) ^ n) := by
    refine (Dimension.vecNorm_le_sqrt_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_)
        (Real.sqrt_nonneg _))
    rw [Real.norm_eq_abs, hcoord, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((3 : ℝ) ^ n)⁻¹),
      div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine ivcells_abs_volumeAverage_le (cube_isDomain z n).2.1 hB fun x hx ↦ ?_
    have hc : closure (cube z n) = Set.pi univ (fun j ↦ Icc (z j - R) (z j + R)) := by
      rw [TwoLevel.chain_cube_eq_pi, closure_pi_set]
      congr 1
      funext j
      change closure (Ioo (z j - R) (z j + R)) = Icc (z j - R) (z j + R)
      exact closure_Ioo (by linarith)
    have hx' : x ∈ Set.pi univ (fun j ↦ Icc (z j - R) (z j + R)) := hc ▸ subset_closure hx
    have hmem (s : ℝ) (hs : s ∈ Icc (z i - R) (z i + R)) :
        Function.update x i s ∈ closure (cube z n) := by
      rw [hc, Set.update_mem_pi_iff_of_mem hx']
      exact fun _ ↦ hs
    have hplus := hmem (z i + R) ⟨by linarith, le_rfl⟩
    have hminus := hmem (z i - R) ⟨le_rfl, by linarith⟩
    exact abs_sub_le_iff.2 ⟨hosc _ hplus _ hminus, hosc _ hminus _ hplus⟩
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans (le_of_eq ?_)
  rw [show -(m - n) = n - m by omega, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  field_simp

end LagrangianIntermittency
