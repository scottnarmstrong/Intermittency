module

public import LagrangianIntermittency.Floor.Face.Bound
public import LagrangianIntermittency.Cubes.MaxPrinciple.Bound
public import LagrangianIntermittency.Peclet.Lower.Moment
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Dimension.Cells
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Exponents.Dimension.Kernel

/-! # The cell gradients of `u_m[ξ]` are at most `d 3^{m-n}` (`sections/06-floor.tex:36-40`)

Steps 1-3 of the proof of `g_{m,n}(ξ) ≤ d`: for every sample, `3^{-(m-n)} |𝔹_Q ξ| ≤ d |ξ|` for each
cell `Q = y + □_n` of `𝒞_n(□_{m-2})`. -/

public section

open MeasureTheory Set Metric Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `u_m[ξ]` as an `H¹(□_m)` function: its a.e. class is `solutionFun` and its gradient `solutionGrad`. -/
theorem liface_exists_h1 [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    ∃ u : H1Function (cube (0 : Vec d) m),
      u.toFun =ᵐ[volume.restrict (cube 0 m)] TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
        (coeffField ν m ω) (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0 ∧
      u.grad =ᵐ[volume.restrict (cube 0 m)] solutionGrad (cube 0 m) (cube_isDomain 0 m)
        (coeffField ν m ω) (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0 := by
  have hdom := cube_isDomain (0 : Vec d) m
  have hU : IsOpenBoundedConvexDomain (cube (0 : Vec d) m) := (compare_cube_domain (0 : Vec d) m).1
  obtain ⟨u, -, huF, hgrad, -⟩ := Weighted.exists_h1_of_isWeakSolution hU
    ((eq_solution_iff (cube (0 : Vec d) m) hdom (coeffField ν m ω)
      (coeffField_isUniformlyElliptic hν m ω hdom.2.1) ξ 0 _).1 rfl)
  exact ⟨u, huF, hgrad⟩

/-- The closed cell `closure (y + □_n)` of `𝒞_n(□_{m-2})` lies in `□_{m-1}`. -/
theorem liface_closedBall_subset {m n : ℤ} (hnm : n + 2 ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) :
    closedBall (latticePt n z) ((3 : ℝ) ^ n / 2) ⊆ cube (0 : Vec d) (m - 1) := by
  have hsub := (cube_cellPartition (d := d) (by omega : n ≤ m - 2) 0).2.1 z hz
  rw [zero_add, Dimension.cube_eq_ball, Dimension.cube_eq_ball] at hsub
  intro x hx
  have h1 : x ∈ closure (ball (latticePt n z) ((3 : ℝ) ^ n / 2)) := by
    rw [closure_ball _ (by positivity)]; exact hx
  have h2 := closure_mono hsub h1
  rw [closure_ball _ (by positivity), mem_closedBall_zero_iff] at h2
  rw [Dimension.cube_eq_ball, mem_ball_zero_iff]
  have : (3 : ℝ) ^ (m - 2) < 3 ^ (m - 1) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
  linarith

/-- The cell matrix applied to `ξ` has norm at most `√d c` once every coordinate of the cell average
of `∇u_m[ξ]` is at most `c`. -/
theorem liface_matVec_norm_le [NeZero d] (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) (ξ : Vec d) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : H1Function (cube (0 : Vec d) m),
      u.toFun =ᵐ[volume.restrict (cube 0 m)] TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
        (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 →
      ∀ i, |volumeAverage (cube (latticePt n z) n) fun x ↦ u.grad x i| ≤ c) :
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ≤
      Real.sqrt d * c := by
  rw [Peclet.lipec_cubeMatrix_mulVec M.nu_pos hnm z hz ω ξ]
  obtain ⟨u, hu1, hu2⟩ := liface_exists_h1 M.nu_pos m ξ ω
  refine (Dimension.vecNorm_le_sqrt_mul_norm _).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hc).2 fun i ↦ ?_) (Real.sqrt_nonneg _))
  have hQV : cube (latticePt n z) n ⊆ cube (0 : Vec d) m := by
    rw [Dimension.cube_eq_ball]
    exact ball_subset_closedBall.trans ((liface_closedBall_subset hnm hz).trans
      (compare_cube_mono 0 (by omega)))
  have hae : (fun x ↦ solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x i) =ᵐ[
      volume.restrict (cube (latticePt n z) n)] fun x ↦ u.grad x i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQV hu2] with x hx
    rw [← hx]
  have hav : volumeAverageVec (cube (latticePt n z) n) (solutionGrad (cube 0 m)
      (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) i =
      volumeAverage (cube (latticePt n z) n) fun x ↦ u.grad x i := by
    simp only [volumeAverageVec, volumeAverage, integral_congr_ae hae]
  rw [hav]
  exact h u hu1 i

/-- **`g_{m,n}(ξ) ≤ d` for every sample** (`06:36-40`, Steps 1-3): for every cell `Q = y + □_n` of
`𝒞_n(□_{m-2})`, `3^{-(m-n)} |𝔹_Q ξ| ≤ d |ξ|`. -/
theorem liface_cellGradient_le (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) (ξ : Vec d) :
    haveI := neZero_of_model M
    (3 : ℝ) ^ (-(m - n)) *
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ≤
        d * vecNorm ξ := by
  have := neZero_of_model M
  have hV : IsOpen (cube (0 : Vec d) m) := (cube_isDomain 0 m).1
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 m).2.1.measure_lt_top.ne
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have h3m : (0 : ℝ) < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hB0 : 0 ≤ Real.sqrt d / 2 * (3 : ℝ) ^ m * vecNorm ξ := by
    positivity [vecNorm_nonneg ξ]
  have hn := liface_matVec_norm_le M hnm hz ω ξ (c := 2 * (Real.sqrt d / 2 * (3 : ℝ) ^ m *
      vecNorm ξ) / (3 : ℝ) ^ n) (by positivity [vecNorm_nonneg ξ]) fun u hu1 i ↦ by
    have hB : ∀ᵐ x ∂volume, x ∈ cube (0 : Vec d) m → |u.toFun x| ≤
        Real.sqrt d / 2 * (3 : ℝ) ^ m * vecNorm ξ := by
      rw [← ae_restrict_iff' hV.measurableSet]
      filter_upwards [limax_abs_solutionFun_le M m ξ ω, hu1] with x h1 h2
      rw [h2]; exact h1
    exact liface_abs_average_le hV (u.hasWeakGradient i) ((u.gradMemL2 i).integrable one_le_two)
      (u.memL2.integrable one_le_two) hB0 hB
      ((liface_closedBall_subset hnm hz).trans (compare_cube_mono 0 (by omega)))
  have h3m' : (3 : ℝ) ^ (-(m - n)) * (3 : ℝ) ^ m = (3 : ℝ) ^ n := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  calc (3 : ℝ) ^ (-(m - n)) * _ ≤ (3 : ℝ) ^ (-(m - n)) * (Real.sqrt d * (2 * (Real.sqrt d / 2 *
        (3 : ℝ) ^ m * vecNorm ξ) / (3 : ℝ) ^ n)) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = d * vecNorm ξ := by
        rw [show (3 : ℝ) ^ (-(m - n)) * (Real.sqrt d * (2 * (Real.sqrt d / 2 * (3 : ℝ) ^ m *
          vecNorm ξ) / (3 : ℝ) ^ n)) = (Real.sqrt d * Real.sqrt d) * ((3 : ℝ) ^ (-(m - n)) *
          (3 : ℝ) ^ m) * vecNorm ξ / (3 : ℝ) ^ n by ring, h3m', Real.mul_self_sqrt (Nat.cast_nonneg d)]
        field_simp

end LagrangianIntermittency
