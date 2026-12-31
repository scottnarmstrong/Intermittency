module

public import AnomalousScaling.Ext.Decor.Cutoff
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Taylor expansion of the mean cutoff test

For fixed lower-shell observations, the lagged factor has mean identity. Its
linear Taylor term therefore integrates to zero. The remaining error uses only
the second moment of the lagged factor.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped Matrix.Norms.Elementwise ContDiff MeasureTheory

namespace AnomalousScaling.Decor

private theorem decor_taylor_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f)
    {C : ℝ} (hC : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ C) (a b : E) :
    ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤ C * ‖b - a‖ ^ 2 := by
  have hdf := hf.differentiable (by norm_num)
  have hddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hLip (z : E) : ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ C * ‖z - a‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ ↦ hddf y) (fun y _ ↦ ?_) (Set.mem_univ _) (Set.mem_univ _)
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hC y
  let L := fderiv ℝ f a
  let g (z : E) := f z - L (z - a)
  have hG (z : E) : HasFDerivAt g (fderiv ℝ f z - L) z := by
    exact (hdf z).hasFDerivAt.sub (L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const a))
  have hr : 0 ≤ ‖b - a‖ := norm_nonneg _
  have hball : Convex ℝ (Metric.closedBall a ‖b - a‖) := convex_closedBall _ _
  have hbound := hball.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ ↦ (hG z).differentiableAt) (fun z hz ↦ by
      rw [(hG z).fderiv]
      have hC₀ := (norm_nonneg _).trans (hC a)
      exact (hLip z).trans (mul_le_mul_of_nonneg_left (by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hz) hC₀))
    (Metric.mem_closedBall_self hr) (by rw [Metric.mem_closedBall, dist_eq_norm])
  simpa only [g, L, sub_self, map_zero, sub_zero, sub_right_comm (f b), mul_assoc, pow_two]
    using hbound

private theorem decor_integral_taylor_bound {E F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → F} (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ C)
    (a : E) {P : Ω → E} (hP : MemLp (fun w ↦ P w - a) 2 μ)
    (hmean : integral μ P = a) :
    Integrable (fun w ↦ f (P w)) μ ∧
    ‖integral μ (fun w ↦ f (P w)) - f a‖ ≤ C * integral μ (fun w ↦ ‖P w - a‖ ^ 2) := by
  let L := fderiv ℝ f a
  let R (A : E) := f A - f a - L (A - a)
  have hR (A : E) : ‖R A‖ ≤ C * ‖A - a‖ ^ 2 := decor_taylor_bound hf hC a A
  have hP₁ : Integrable (fun w ↦ P w - a) μ := hP.integrable (by norm_num)
  have hPi : Integrable P μ := by
    have he : ((fun w ↦ P w - a) + fun _ ↦ a) = P :=
      funext fun w ↦ sub_add_cancel (P w) a
    rw [← he]
    exact hP₁.add (integrable_const _)
  have hP₂ : Integrable (fun w ↦ ‖P w - a‖ ^ 2) μ := hP.integrable_norm_pow (by decide)
  have hRcont : Continuous R :=
    (hf.continuous.sub continuous_const).sub (L.continuous.comp (continuous_id.sub continuous_const))
  have hRi : Integrable (fun w ↦ R (P w)) μ := by
    refine (hP₂.const_mul C).mono' (hRcont.comp_aestronglyMeasurable hPi.1) (ae_of_all _ ?_)
    exact fun w ↦ hR (P w)
  have hLi : Integrable (fun w ↦ L (P w - a)) μ := L.integrable_comp hP₁
  have hFi : Integrable (fun w ↦ f (P w)) μ := by
    have hF : ((fun w ↦ R (P w)) + (fun w ↦ L (P w - a))) + (fun _ ↦ f a) =
        (fun w ↦ f (P w)) := by
      funext w
      change R (P w) + L (P w - a) + f a = f (P w)
      dsimp [R]
      abel
    rw [← hF]
    exact (hRi.add hLi).add (integrable_const _)
  have hΔ : integral μ (fun w ↦ P w - a) = 0 := by
    rw [integral_sub hPi (integrable_const a), hmean, integral_const, probReal_univ,
      one_smul, sub_self]
  have hL0 : integral μ (fun w ↦ L (P w - a)) = 0 :=
    (L.integral_comp_comm hP₁).trans (by rw [hΔ]; exact L.map_zero)
  have hF₀ : Integrable (fun w ↦ f (P w) - f a) μ := hFi.sub (integrable_const (f a))
  have hEq : integral μ (fun w ↦ f (P w)) - f a = integral μ (fun w ↦ R (P w)) := by
    change _ = integral μ (fun w ↦ (f (P w) - f a) - L (P w - a))
    rw [integral_sub hF₀ hLi, hL0, sub_zero, integral_sub hFi (integrable_const (f a)),
      integral_const, probReal_univ, one_smul]
  refine ⟨hFi, ?_⟩
  rw [hEq, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hRi.norm (hP₂.const_mul _) fun w ↦ hR (P w))

/-- If the lagged matrix has mean identity, its second moment controls the
change in the expected cutoff test. -/
theorem cutoffSlopeTest_mean_estimate (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 → ∀ x : Vec d,
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (P : Ω → Mat d), MemLp (fun w ↦ P w - 1) 2 μ → integral μ P = 1 →
      Integrable (fun w ↦ cutoffSlopeTest p x (P w)) μ ∧
      ‖integral μ (fun w ↦ cutoffSlopeTest p x (P w)) - cutoffSlopeTest p x 1‖ ≤
        C * vecNorm x ^ p * integral μ (fun w ↦ ‖P w - 1‖ ^ 2) := by
  obtain ⟨C, hC, htest⟩ := cutoffSlopeTest_estimates d
  refine ⟨C, hC, ?_⟩
  intro p hp hp₂ x Ω _ μ _ P hP hmean
  exact decor_integral_taylor_bound ((contDiff_cutoffSlopeTest p x).of_le (by simp))
    (fun B ↦ (htest p hp hp₂ x).1 B 2 le_rfl) 1 hP hmean

end AnomalousScaling.Decor
