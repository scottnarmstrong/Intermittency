module

public import IntermittentField.Frozen.Defs.chainOscillation
public import AnomalousScaling.Weighted.Basic.Affine
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport

/-!
# The weak maximum principle for `u_m[ξ]`

GT01 Thm 8.1 (`03-cubes.tex:78`, `05:95`, `06:28`): the solution `u_m[ξ]` of the unit-cube
Dirichlet problem with affine datum `ℓ_ξ` satisfies `|u_m[ξ]| ≤ ½ ‖ξ‖₁ 3^m ≤ ½ √d 3^m |ξ|` a.e.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `‖ξ‖₁ ≤ √d |ξ|`. -/
theorem limax_sum_abs_le (ξ : Vec d) : ∑ i, |ξ i| ≤ Real.sqrt d * vecNorm ξ := by
  rw [← Real.sqrt_sq (vecNorm_nonneg ξ), vecNorm_sq_eq_vecNormSq,
    ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i ↦ |ξ i|)).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq])

/-- GT01 Thm 8.1 for `u_m[ξ]`: `|u_m[ξ]| ≤ ½ √d 3^m |ξ|` almost everywhere on `□_m`. -/
theorem limax_abs_solutionFun_le (M : ABKModel d) (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m),
      |TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x| ≤
        Real.sqrt d / 2 * (3 : ℝ) ^ m * vecNorm ξ := by
  have := neZero_of_model M
  set U := cube (0 : Vec d) m
  set a := coeffField M.nu m ω
  have hdom := cube_isDomain (0 : Vec d) m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hdom.2.1
  have hU : IsOpenBoundedConvexDomain U := (compare_cube_domain (0 : Vec d) m).1
  have : IsFiniteMeasure (volumeMeasureOn U) :=
    hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  obtain ⟨u, ⟨ψ, hψ⟩, huF, -, husol⟩ := Weighted.exists_h1_of_isWeakSolution hU
    ((eq_solution_iff U hdom a ha ξ 0 _).1 rfl)
  set v := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ
  have hv : v.toFun = vecDot ξ := funext fun x ↦
    H1Function.affineOnIsSobolevRegularDomain_apply hU.isSobolevRegularDomain ξ x
  have hsol : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) = 0 := by
    intro φ
    rw [husol φ, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
    rw [hx]
    simp [vecDot]
  have hmatch : MemH10 U fun x ↦ u.toFun x - v.toFun x := by
    refine ⟨ψ, funext fun x ↦ ?_⟩
    rw [hψ, hv]
    exact (add_sub_cancel_left _ _).symm
  set D := (∑ i, |ξ i|) * ((3 : ℝ) ^ m / 2) with hD
  have hℓ : ∀ y ∈ U, |vecDot ξ y| ≤ D := by
    intro y hy
    have hy' : y ∈ cube (0 : Vec d) m := hy
    rw [cube_zero_eq, mem_openCubeSet_originCube_iff] at hy'
    rw [hD, vecDot, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith only [(hy' i).1], by linarith only [(hy' i).2]⟩) (abs_nonneg _)
  have hup := Weighted.ae_le_of_matched_trace hU ha hsol hmatch (M := D) fun y hy ↦ by
    rw [hv]
    exact (abs_le.1 (hℓ y hy)).2
  have hlo := Weighted.ae_le_of_matched_trace hU ha (u := -u) (v := -v) (M := D)
    (fun φ ↦ by
      have h : ∀ x, vecDot (matVecMul (a x) ((-u).grad x)) (φ.toH1Function.grad x) =
          -vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) := fun x ↦ by
        rw [H1Function.neg_grad, matVecMul_neg, vecDot_neg_left]
      change ∫ x in U, vecDot (matVecMul (a.toFun x) ((-u).grad x)) (φ.toH1Function.grad x) = 0
      simp only [h, integral_neg, hsol φ, neg_zero])
    (by
      obtain ⟨χ, hχ⟩ := hmatch
      refine ⟨-χ, funext fun x ↦ ?_⟩
      change ((-1 : ℝ) • χ.toH1Function).toFun x = (-u).toFun x - (-v).toFun x
      simp only [H1Function.smul_toFun, H1Function.neg_toFun, congrFun hχ x]
      ring)
    fun y hy ↦ by
      simp only [H1Function.neg_toFun, hv]
      linarith only [(abs_le.1 (hℓ y hy)).1]
  have huF' : u.toFun =ᵐ[volume.restrict U]
      TwoLevel.solutionFun (cube 0 m) hdom a ha ξ 0 := huF
  have h3 : (0 : ℝ) < 3 ^ m := zpow_pos (by norm_num) m
  filter_upwards [hup, hlo, huF'] with y h1 h2 h3'
  simp only [H1Function.neg_toFun] at h2
  rw [← h3']
  have hs := mul_le_mul_of_nonneg_right (limax_sum_abs_le ξ) h3.le
  refine abs_le.2 ⟨by linarith only [h2, hs, hD], by linarith only [h1, hs, hD]⟩
