module

public import IntermittentField.Second.Spectrum.Cov
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import AnomalousScaling.Model.Core.Facts
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# `𝖪` is `C²` (`sections/10-second.tex:92`)

Two differentiations under the expectation, dominated by the `L²` random variable controlling the
shell and its two derivatives on balls.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- A linear map on `ℝ^d` is bounded by `d` times its bound on the coordinate vectors. -/
private theorem sospec_norm_le_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Vec d →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖T (Pi.single k 1)‖ ≤ C) :
    ‖T‖ ≤ d * C := by
  refine T.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : T v = ∑ k, v k • T (Pi.single k 1) := by
    conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Vec d) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul]
  rw [hv]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖v k • T (Pi.single k 1)‖ ≤ ∑ _k : Fin d, ‖v‖ * C :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm v k) (h k) (norm_nonneg _) (norm_nonneg _)
    _ = d * C * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem sospec_vecNorm_single (k : Fin d) :
    Book.Ch02.vecNorm (Pi.single k 1 : Vec d) ≤ 1 := by
  unfold Book.Ch02.vecNorm
  simp

private noncomputable def entryL (a b : Fin d) : Mat d →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap

private theorem entryL_deriv_le (a b : Fin d) (D : Vec d →L[ℝ] Mat d) :
    ‖(entryL a b).comp D‖ ≤ d * ShellField.matrixDerivativeNorm D := by
  refine sospec_norm_le_single _ (ShellField.matrixDerivativeNorm_nonneg D) fun k ↦ ?_
  change |D (Pi.single k 1) a b| ≤ _
  exact (Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans
    (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm D _ (sospec_vecNorm_single k))

private theorem entryL_secondDeriv_le (a b : Fin d)
    (H : Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :
    ‖(ContinuousLinearMap.compL ℝ (Vec d) (Mat d) ℝ (entryL a b)).comp H‖ ≤
      d * (d * ShellField.matrixSecondDerivativeNorm H) := by
  have h0 := ShellField.matrixSecondDerivativeNorm_nonneg H
  refine sospec_norm_le_single _ (by positivity) fun k ↦ ?_
  refine (entryL_deriv_le a b (H (Pi.single k 1))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (ShellField.matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm H _
      (sospec_vecNorm_single k)) (Nat.cast_nonneg d)

variable {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- `𝖪` is `C²` (`sections/10-second.tex:92`). -/
theorem sospec_K_contDiff (a b l c : Fin d) : ContDiff ℝ 2 (sospecK μ₀ a b l c) := by
  set F : Vec d → ShellField d → ℝ := fun z j ↦ j z a b * j 0 l c with hF
  set F' : Vec d → ShellField d → (Vec d →L[ℝ] ℝ) :=
    fun z j ↦ j 0 l c • (entryL a b).comp (ShellField.deriv j z) with hF'
  set F'' : Vec d → ShellField d → (Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) :=
    fun z j ↦ j 0 l c •
      (ContinuousLinearMap.compL ℝ (Vec d) (Mat d) ℝ (entryL a b)).comp
        (ShellField.secondDeriv j z) with hF''
  have hent : Measurable fun j : ShellField d ↦ j 0 l c := ShellField.measurable_eval_entry 0 l c
  have hm : ∀ z, AEStronglyMeasurable (F z) μ₀ := fun z ↦
    ((ShellField.measurable_eval_entry z a b).mul hent).aestronglyMeasurable
  have hm' : ∀ z, AEStronglyMeasurable (F' z) μ₀ := fun z ↦ by
    have hc : Continuous fun j : ShellField d ↦ ShellField.deriv j z :=
      (continuous_eval_const z).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    exact hent.aestronglyMeasurable.smul
      ((ContinuousLinearMap.compL ℝ (Vec d) (Mat d) ℝ
        (entryL a b)).continuous.comp hc).aestronglyMeasurable
  have hm'' : ∀ z, AEStronglyMeasurable (F'' z) μ₀ := fun z ↦ by
    have hc : Continuous fun j : ShellField d ↦ ShellField.secondDeriv j z :=
      (continuous_eval_const z).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    exact hent.aestronglyMeasurable.smul
      ((ContinuousLinearMap.compL ℝ (Vec d) (Vec d →L[ℝ] Mat d) (Vec d →L[ℝ] ℝ)
        (ContinuousLinearMap.compL ℝ (Vec d) (Mat d) ℝ
          (entryL a b))).continuous.comp hc).aestronglyMeasurable
  have hlocal : ∀ z₀ : Vec d, ∃ B : ShellField d → ℝ, Integrable B μ₀ ∧
      Integrable (F z₀) μ₀ ∧ Integrable (F' z₀) μ₀ ∧
      ∀ᵐ j ∂μ₀, ∀ z ∈ ball z₀ 1, ‖F' z j‖ ≤ d * B j ∧ ‖F'' z j‖ ≤ d * (d * B j) := by
    intro z₀
    obtain ⟨G, hG, hb⟩ := sospec_dominator M (‖z₀‖ + 1)
    rw [hlaw] at hG hb
    have hGG : Integrable (fun j ↦ G j * G j) μ₀ := hG.integrable_mul hG
    have hpt : ∀ᵐ j ∂μ₀, ∀ z ∈ ball z₀ 1, |j 0 l c| ≤ G j ∧
        ShellField.matrixDerivativeNorm (ShellField.deriv j z) ≤ G j ∧
        ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j z) ≤ G j := by
      filter_upwards [hb] with j hj z hz
      have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
        rw [mem_ball_iff_norm] at hz
        have := norm_le_norm_add_norm_sub' z z₀
        linarith
      have h0 := (hj 0 (by rw [norm_zero]; positivity)).1
      exact ⟨(Book.Ch02.abs_entry_le_matrixOperatorNorm _ l c).trans h0, (hj z hz').2⟩
    have hB : ∀ᵐ j ∂μ₀, ∀ z ∈ ball z₀ 1, ‖F' z j‖ ≤ d * (G j * G j) ∧
        ‖F'' z j‖ ≤ d * (d * (G j * G j)) := by
      filter_upwards [hpt] with j hj z hz
      obtain ⟨h0, h1, h2⟩ := hj z hz
      have hG0 : 0 ≤ G j := (abs_nonneg _).trans h0
      constructor
      · simp only [hF', norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul h0 ((entryL_deriv_le a b _).trans
          (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))) (norm_nonneg _) hG0).trans_eq ?_
        ring
      · refine (ContinuousLinearMap.opNorm_smul_le (j 0 l c) ((ContinuousLinearMap.compL ℝ (Vec d)
          (Mat d) ℝ (entryL a b)).comp (ShellField.secondDeriv j z))).trans ?_
        rw [Real.norm_eq_abs]
        refine (mul_le_mul h0 ((entryL_secondDeriv_le a b _).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d))
            (Nat.cast_nonneg d))) (ContinuousLinearMap.opNorm_nonneg _) hG0).trans_eq ?_
        ring
    refine ⟨fun j ↦ G j * G j, hGG, ?_, ?_, hB⟩
    · exact sospec_integrable_mul hlaw z₀ 0 a b l c
    · refine (hGG.const_mul (d : ℝ)).mono' (hm' z₀) ?_
      filter_upwards [hB] with j hj
      exact (hj z₀ (mem_ball_self one_pos)).1
  have h1 : ∀ z₀, HasFDerivAt (fun z ↦ ∫ j, F z j ∂μ₀) (∫ j, F' z₀ j ∂μ₀) z₀ := by
    intro z₀
    obtain ⟨B, hBi, hi, -, hb⟩ := hlocal z₀
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun j ↦ d * B j)
      (ball_mem_nhds z₀ one_pos) (Filter.Eventually.of_forall hm) hi (hm' z₀) ?_
      (hBi.const_mul _) (Filter.Eventually.of_forall fun j z _ ↦ ?_)
    · filter_upwards [hb] with j hj z hz
      exact (hj z hz).1
    · exact (((entryL a b).hasFDerivAt.comp z (ShellField.hasFDerivAt j z)).mul_const
        (j 0 l c))
  have h2 : ∀ z₀, HasFDerivAt (fun z ↦ ∫ j, F' z j ∂μ₀) (∫ j, F'' z₀ j ∂μ₀) z₀ := by
    intro z₀
    obtain ⟨B, hBi, -, hi', hb⟩ := hlocal z₀
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun j ↦ d * (d * B j))
      (ball_mem_nhds z₀ one_pos) (Filter.Eventually.of_forall hm') hi' (hm'' z₀) ?_
      ((hBi.const_mul _).const_mul _) (Filter.Eventually.of_forall fun j z _ ↦ ?_)
    · filter_upwards [hb] with j hj z hz
      exact (hj z hz).2
    · exact ((ContinuousLinearMap.compL ℝ (Vec d) (Mat d) ℝ
        (entryL a b)).hasFDerivAt.comp z (ShellField.deriv_hasFDerivAt j z)).const_smul (j 0 l c)
  have h3 : Continuous fun z ↦ ∫ j, F'' z j ∂μ₀ := by
    refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
    obtain ⟨B, hBi, -, -, hb⟩ := hlocal z₀
    refine continuousAt_of_dominated (bound := fun j ↦ d * (d * B j))
      (Filter.Eventually.of_forall hm'') ?_ ((hBi.const_mul _).const_mul _)
      (Filter.Eventually.of_forall fun j ↦ ?_)
    · filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
      filter_upwards [hb] with j hj
      exact (hj z hz).2
    · exact ((continuous_const.clm_comp (ShellField.secondDeriv j).continuous).const_smul
        (j 0 l c)).continuousAt
  exact (contDiff_succ_iff_hasFDerivAt (n := 1)).2
    ⟨fun z ↦ ∫ j, F' z j ∂μ₀, contDiff_one_iff_hasFDerivAt.2 ⟨_, h3, h2⟩, h1⟩

end IntermittentField
