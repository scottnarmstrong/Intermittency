module

public import LagrangianIntermittency.Floor.Face.Cell
import IntermittentField.Dissipation.Chain.Top
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Box

/-! # Hölder bounds on the cell gradients (`sections/06-floor.tex:44-47`, (e.floor.max))

If `u_m[ξ]` has a representative `v` on `□_{m-1}` with `|v(x) - v(w)| ≤ H |x - w|^α`, the cell
gradients satisfy `|(∂ᵢu)_Q| ≤ H (3^n)^{α-1}` and `3^{-(m-n)} |𝔹_Q ξ| ≤ √d H 3^{-(m-n)} (3^n)^{α-1}`.
With `H = C_reg 3^{(1-α)Z/2} 3^{(1-α)m} M_m` and `M_m ≤ (√d/2)|ξ|` (the maximum principle), this is
(e.floor.max). -/

public section

open MeasureTheory Set Metric Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem liface_vecNorm_smul_basis {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    vecNorm (t • basisVec i) = t := by
  refine (sq_eq_sq₀ (vecNorm_nonneg _) ht).1 ?_
  rw [vecNorm_sq_eq_vecNormSq, vecNormSq_smul, vecNormSq_basisVec, mul_one]

/-- **Cell averages of a Hölder function.** -/
theorem liface_abs_average_le_holder {V : Set (Vec d)} (hV : IsOpen V) {u g : Vec d → ℝ} {i : Fin d}
    (hw : HasWeakPartialDerivOn V i u g) (hg : IntegrableOn g V) (hu : IntegrableOn u V)
    {H α : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hHold : ∀ c : Vec d, ∀ᵐ x ∂volume, x ∈ V → x + c ∈ V → |u x - u (x + c)| ≤ H * vecNorm c ^ α)
    {y : Vec d} {n : ℤ} (hQ : closedBall y ((3 : ℝ) ^ n / 2) ⊆ V) :
    |volumeAverage (cube y n) g| ≤ H * ((3 : ℝ) ^ n) ^ α / (3 : ℝ) ^ n := by
  have hr : (0 : ℝ) < (3 : ℝ) ^ n / 2 := by positivity
  refine liface_abs_average_le_of_integral (Fin.pos_iff_nonempty.2 ⟨i⟩) ?_
  have h := liface_abs_integral_le hV hw hg hu hr hQ
    (K := fun δ ↦ H * (2 * ((3 : ℝ) ^ n / 2) + δ) ^ α)
    (continuous_const.mul ((Real.continuous_rpow_const hα).comp (by fun_prop)))
    (fun δ hδ ↦ by positivity) fun δ hδ hsub ↦ by
      filter_upwards [hHold ((2 * ((3 : ℝ) ^ n / 2) + δ) • basisVec i)] with x hx hmem hxi
      rw [liface_vecNorm_smul_basis (by positivity)] at hx
      exact hx (hsub hmem) (hsub (liface_shift_mem hr.le hδ.le hmem hxi))
  simpa only [add_zero, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using h

/-- **The cell gradients of `u_m[ξ]` from a Hölder representative on `□_{m-1}`.** -/
theorem liface_cellGradient_le_holder (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) (ξ : Vec d) {α H : ℝ} (hα : 0 ≤ α)
    (hH : 0 ≤ H) {v : Vec d → ℝ}
    (hvu : haveI := neZero_of_model M
      v =ᵐ[volume.restrict (cube (0 : Vec d) (m - 1))] TwoLevel.solutionFun (cube 0 m)
        (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)
    (hv : ∀ x ∈ cube (0 : Vec d) (m - 1), ∀ w ∈ cube (0 : Vec d) (m - 1),
      |v x - v w| ≤ H * vecNorm (x - w) ^ α) :
    haveI := neZero_of_model M
    (3 : ℝ) ^ (-(m - n)) *
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ≤
        Real.sqrt d * (H * ((3 : ℝ) ^ n) ^ α / (3 : ℝ) ^ n) * (3 : ℝ) ^ (-(m - n)) := by
  have := neZero_of_model M
  have hV : IsOpen (cube (0 : Vec d) (m - 1)) := (cube_isDomain 0 (m - 1)).1
  have hVm : cube (0 : Vec d) (m - 1) ⊆ cube 0 m := compare_cube_mono 0 (by omega)
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 m).2.1.measure_lt_top.ne
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (liface_matVec_norm_le M hnm hz ω ξ (by positivity)
    fun u hu1 i ↦ ?_) (by positivity)
  have hae : ∀ᵐ x ∂volume, x ∈ cube (0 : Vec d) (m - 1) → u.toFun x = v x := by
    rw [← ae_restrict_iff' hV.measurableSet]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVm hu1, hvu] with x h1 h2
    rw [h1, h2]
  refine liface_abs_average_le_holder hV ((u.hasWeakGradient i).restrict hV hVm)
    ((show IntegrableOn (fun x ↦ u.grad x i) (cube (0 : Vec d) m) volume from
      (u.gradMemL2 i).integrable one_le_two).mono_set hVm)
    ((show IntegrableOn u.toFun (cube (0 : Vec d) m) volume from
      u.memL2.integrable one_le_two).mono_set hVm)
    hα hH (fun c ↦ ?_)
    ((liface_closedBall_subset hnm hz))
  have hae' : ∀ᵐ x ∂volume, x + c ∈ cube (0 : Vec d) (m - 1) → u.toFun (x + c) = v (x + c) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae hae
  filter_upwards [hae, hae'] with x h1 h2 hx hxc
  rw [h1 hx, h2 hxc]
  have := hv x hx (x + c) hxc
  rwa [show x - (x + c) = -c by abel, show vecNorm (-c) = vecNorm c by simp [vecNorm]] at this

private theorem liface_exponent_arith (α : ℝ) (m n : ℤ) :
    (3 : ℝ) ^ ((1 - α) * (m : ℝ)) * ((3 : ℝ) ^ n) ^ α / (3 : ℝ) ^ n * (3 : ℝ) ^ (-(m - n)) =
      (3 : ℝ) ^ (-α * ((m : ℝ) - n)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [← Real.rpow_intCast 3 n, ← Real.rpow_mul h3.le, ← Real.rpow_intCast 3 (-(m - n)),
    div_eq_mul_inv, ← Real.rpow_neg h3.le, ← Real.rpow_add h3, ← Real.rpow_add h3,
    ← Real.rpow_add h3]
  congr 1
  push_cast
  ring

/-- **(e.floor.max)** (`06:44-47`) for one cell, on the event of the Hölder estimate (`liholder_main`
at `y = 0`, `j = m`, in its second form): if `v` represents `u_m[ξ]` on `□_{m-1}` and
`|v(x) - v(w)| ≤ C E (3^{(1-α)m} M) |x - w|^α` there, with `M = cubeOscillation (□_m) m u_m[ξ]`,
then `3^{-(m-n)} |𝔹_Q ξ| ≤ (d/2) C E 3^{-α(m-n)} |ξ|`. -/
theorem liface_max_le (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) (ξ : Vec d) {α C E : ℝ} (hα : 0 ≤ α)
    (hC : 0 ≤ C) (hE : 0 ≤ E) {v : Vec d → ℝ}
    (hvu : haveI := neZero_of_model M
      v =ᵐ[volume.restrict (cube (0 : Vec d) (m - 1))] TwoLevel.solutionFun (cube 0 m)
        (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)
    (hv : haveI := neZero_of_model M
      ∀ x ∈ cube (0 : Vec d) (m - 1), ∀ w ∈ cube (0 : Vec d) (m - 1),
        |v x - v w| ≤ C * E * ((3 : ℝ) ^ ((1 - α) * (m : ℝ)) * cubeOscillation (cube (0 : Vec d) m) m
          (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) *
          vecNorm (x - w) ^ α) :
    haveI := neZero_of_model M
    (3 : ℝ) ^ (-(m - n)) *
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ≤
        d / 2 * C * E * (3 : ℝ) ^ (-α * ((m : ℝ) - n)) * vecNorm ξ := by
  have := neZero_of_model M
  set sf := TwoLevel.solutionFun (cube (0 : Vec d) m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 with hsf
  have h3m : (0 : ℝ) < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 m).2.1.measure_lt_top.ne
  obtain ⟨u, hu1, -⟩ := liface_exists_h1 M.nu_pos m ξ ω
  have hB0 : 0 ≤ Real.sqrt d / 2 * (3 : ℝ) ^ m * vecNorm ξ := by positivity [vecNorm_nonneg ξ]
  have hosc : cubeOscillation (cube (0 : Vec d) m) m sf ≤ Real.sqrt d / 2 * vecNorm ξ := by
    have := chainPath_oscillation_le (P := cube (0 : Vec d) m) (u := sf)
      (by rw [TwoLevel.chain_volume_cube]; positivity)
      (u.memL2.aestronglyMeasurable.aemeasurable.congr hu1) hB0
      (limax_abs_solutionFun_le M m ξ ω) m
    refine this.trans_eq ?_
    rw [zpow_neg]; field_simp
  set H : ℝ := C * E * ((3 : ℝ) ^ ((1 - α) * (m : ℝ)) * (Real.sqrt d / 2 * vecNorm ξ)) with hH
  have hH0 : 0 ≤ H := by positivity [vecNorm_nonneg ξ]
  have h := liface_cellGradient_le_holder M hnm hz ω ξ hα hH0 hvu fun x hx w hw ↦
    (hv x hx w hw).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hosc (by positivity)) (by positivity))
      (Real.rpow_nonneg (vecNorm_nonneg _) _))
  refine h.trans_eq ?_
  rw [hH, ← liface_exponent_arith α m n]
  have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)
  linear_combination (1 / 2 * C * E * ((3 : ℝ) ^ ((1 - α) * (m : ℝ)) * ((3 : ℝ) ^ n) ^ α /
    (3 : ℝ) ^ n * (3 : ℝ) ^ (-(m - n))) * vecNorm ξ) * this

end LagrangianIntermittency
