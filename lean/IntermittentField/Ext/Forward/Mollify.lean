module

public import IntermittentField.Ext.Forward.Operator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Mollification and second order operators

Mollification of a compactly supported `C²` function, with convergence of a second order operator with
linear coefficients (proof of *Matrix multiplicative chaos*, Proposition 2.9, `06-pf-brownian.tex:38`).
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff Convolution

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [FiniteDimensional ℝ E]

section Conv

variable [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def fwdRad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem fwdRad_pos (n : ℕ) : 0 < fwdRad n := Nat.one_div_pos_of_nat

private theorem fwdRad_le (n : ℕ) : fwdRad n ≤ 1 := by
  simpa [fwdRad] using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)

private noncomputable def fwdBump (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨fwdRad n / 2, fwdRad n, half_pos (fwdRad_pos n), half_lt_self (fwdRad_pos n)⟩

private noncomputable def fwdMoll (n : ℕ) (g : E → F) : E → F :=
  (fwdBump n).normed (Measure.addHaar : Measure E)
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] g

private theorem fwdMoll_fderiv [CompleteSpace F] (n : ℕ) {g : E → F} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : fderiv ℝ (fwdMoll n g) = fwdMoll n (fderiv ℝ g) := by
  funext x
  have h := hc.hasFDerivAt_convolution_right (μ := (Measure.addHaar : Measure E))
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    ((fwdBump n).continuous_normed (μ := (Measure.addHaar : Measure E))).locallyIntegrable hg x
  exact h.fderiv

private theorem fwdMoll_norm_le [CompleteSpace F] (n : ℕ) {g : E → F} (hg : Continuous g) {x : E} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ y, ‖y - x‖ < 1 → ‖g y‖ ≤ ε) : ‖fwdMoll n g x‖ ≤ ε := by
  rw [← dist_zero_right]
  exact dist_convolution_le hε (fwdBump n).support_normed_eq.subset (fwdBump n).nonneg_normed
    (fwdBump n).integral_normed hg.aestronglyMeasurable fun y hy ↦ by
      rw [dist_zero_right]
      exact h y ((mem_ball_iff_norm.1 hy).trans_le (fwdRad_le n))

private theorem fwdMoll_tendsto [CompleteSpace F] {g : E → F} (hg : Continuous g) (x : E) :
    Tendsto (fun n ↦ fwdMoll n g x) atTop (𝓝 (g x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    (φ := fun n ↦ fwdBump n) tendsto_one_div_add_atTop_nhds_zero_nat hg x

private theorem fwdMoll_smooth (n : ℕ) {g : E → ℝ} (hg : Continuous g) :
    ContDiff ℝ ∞ (fwdMoll n g) :=
  (fwdBump n).hasCompactSupport_normed.contDiff_convolution_left _ (fwdBump n).contDiff_normed
    hg.locallyIntegrable

private theorem fwdMoll_compact (n : ℕ) {g : E → ℝ} (hc : HasCompactSupport g) :
    HasCompactSupport (fwdMoll n g) :=
  (fwdBump n).hasCompactSupport_normed.convolution _ hc

end Conv

/-- Mollification: a compactly supported `C²` function is a pointwise limit of smooth compactly
supported functions, with convergence of the operator and with common bounds. -/
theorem exists_fwd_mollify (c : ι → ℝ) (b b' : ι → E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∃ (C : ℝ) (g : ℕ → E → ℝ), (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n x, |g n x| ≤ C) ∧ (∀ n x, |fwdOp c b b' (g n) x| ≤ C) ∧
      (∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) ∧
      ∀ x, Tendsto (fun n ↦ fwdOp c b b' (g n) x) atTop (𝓝 (fwdOp c b b' f x)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hc1 : HasCompactSupport (fderiv ℝ f) := hc.fderiv (𝕜 := ℝ)
  have hH : Continuous H := hf1.continuous_fderiv one_ne_zero
  have hHc : HasCompactSupport H := hc1.fderiv (𝕜 := ℝ)
  have hD (n : ℕ) : fderiv ℝ (fderiv ℝ (fwdMoll n f)) = fwdMoll n H := by
    rw [fwdMoll_fderiv n (hf.of_le (by norm_num)) hc, fwdMoll_fderiv n hf1 hc1]
  obtain ⟨M₀, hM₀⟩ : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, ‖H x‖ ≤ M :=
    HasCompactSupport.exists_bound_of_continuous (f := H) hHc hH
  obtain ⟨R, hR⟩ := hHc.isCompact.isBounded.subset_closedBall (0 : E)
  have hM0 : 0 ≤ M := (norm_nonneg (H 0)).trans (hM 0)
  let S := ∑ i, |c i| * (‖b i‖ * ‖b' i‖)
  have hS : 0 ≤ S := by positivity
  let K := S * ((1 + (|R| + 1)) ^ 2 * M)
  have hK (x : E) (n : ℕ) : (1 + ‖x‖) ^ 2 * ‖fwdMoll n H x‖ ≤ (1 + (|R| + 1)) ^ 2 * M := by
    by_cases hx : ‖x‖ ≤ |R| + 1
    · have h := fwdMoll_norm_le (F := E →L[ℝ] E →L[ℝ] ℝ) n hH (x := x) hM0 fun y _ ↦ hM y
      gcongr
    · have h := fwdMoll_norm_le (F := E →L[ℝ] E →L[ℝ] ℝ) n hH (x := x) le_rfl fun y hy ↦ by
        have hy2 : y ∉ tsupport H := fun h' ↦ by
          have h3 := mem_closedBall_zero_iff.1 (hR h')
          have h4 := norm_sub_norm_le x y
          rw [norm_sub_rev] at h4
          linarith [le_abs_self R]
        rw [image_eq_zero_of_notMem_tsupport hy2]
        exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le
      have h0 : ‖fwdMoll n H x‖ = 0 := le_antisymm h (by positivity)
      rw [h0, mul_zero]
      positivity
  refine ⟨max M₀ K, fun n ↦ fwdMoll n f, fun n ↦ fwdMoll_smooth n hf.continuous,
    fun n ↦ fwdMoll_compact n hc, fun n x ↦ ?_, fun n x ↦ ?_,
    fwdMoll_tendsto hf.continuous, fun x ↦ ?_⟩
  · exact (fwdMoll_norm_le n hf.continuous ((norm_nonneg _).trans (hM₀ 0))
      fun y _ ↦ hM₀ y).trans (le_max_left _ _)
  · refine ((abs_fwdOp_le c b b' _ x).trans (mul_le_mul_of_nonneg_left ?_ hS)).trans
      (le_max_right _ _)
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hD]
    exact hK x n
  · have h : Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ (fwdMoll n f)) x) atTop (𝓝 (H x)) := by
      simp_rw [hD]
      exact fwdMoll_tendsto hH x
    refine tendsto_finsetSum _ fun i _ ↦ Tendsto.const_mul _ ?_
    have hev : Continuous fun A : E →L[ℝ] E →L[ℝ] ℝ ↦ A (b i x) (b' i x) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    exact (hev.tendsto (H x)).comp h

end IntermittentField
