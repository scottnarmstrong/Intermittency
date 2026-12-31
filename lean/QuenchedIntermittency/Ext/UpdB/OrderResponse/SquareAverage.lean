module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Sub-Gaussian bounds on quadratic averages

Jensen's inequality applies to the spatial energy and to the finite
sum of squares of the low-frequency coefficients. -/

public section

open MeasureTheory AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency

/-- A quadratic average of uniformly sub-Gaussian random variables has the same
bound, with no independence assumption on the variables being averaged. -/
theorem qordPsi2Norm_squareAverage {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} [SFinite μ] [IsProbabilityMeasure ν]
    {F : Ω × X → ℝ} (hF : Measurable F) (hSq : ∀ ω, Integrable (fun x ↦ F (ω, x) ^ 2) ν)
    {A : ℝ} (hA : 0 ≤ A)
    (hGauss : ∀ᵐ x ∂ν, psi2Norm (fun ω ↦ F (ω, x)) μ ≤ ENNReal.ofReal A) :
    psi2Norm (fun ω ↦ Real.sqrt (∫ x, F (ω, x) ^ 2 ∂ν)) μ ≤ ENNReal.ofReal A := by
  rw [← add_zero A]
  apply le_ofReal_of_forall_pos (f := fun ε ↦ A + ε) (continuous_const.add continuous_id)
  intro ε hε
  let B := A + ε
  have hB : 0 < B := add_pos_of_nonneg_of_pos hA hε
  apply psi2Norm_le_of_lintegral_le hB
  let H (p : Ω × X) := ENNReal.ofReal (Real.exp (F p ^ 2 / B ^ 2))
  have hH : Measurable H := (Real.continuous_exp.measurable.comp
    ((hF.pow_const 2).div_const _)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, ∫⁻ x, H (ω, x) ∂ν ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      let g (x : X) := F (ω, x) ^ 2 / B ^ 2
      have hg : Integrable g ν := (hSq ω).div_const _
      have he : AEStronglyMeasurable (Real.exp ∘ g) ν :=
        (Real.continuous_exp.measurable.comp ((hF.comp measurable_prodMk_left).pow_const 2 |>.div_const _)).aestronglyMeasurable
      by_cases hi : Integrable (Real.exp ∘ g) ν
      · change ENNReal.ofReal (Real.exp (_ / B ^ 2)) ≤ _
        rw [← integral_div]
        have hj := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
          isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _) hg hi
        refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le) he,
          ENNReal.ofReal_toReal]
        exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).1 hi.2).ne
      · have ht : (∫⁻ x, H (ω, x) ∂ν) = ⊤ := by
          by_contra hn
          exact hi ⟨he, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).2 (lt_top_iff_ne_top.mpr hn)⟩
        rw [ht]
        exact le_top
    _ = ∫⁻ x, ∫⁻ ω, H (ω, x) ∂μ ∂ν := lintegral_lintegral_swap hH.aemeasurable
    _ ≤ ∫⁻ _ : X, (2 : ℝ≥0∞) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hGauss] with x hx
      have ht := lintegral_exp_sq_le_two_of_lt (hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hB).2
        (lt_add_of_pos_right A hε)))
      simpa only [H, Real.norm_eq_abs, sq_abs] using ht
    _ = 2 := by simp

end QuenchedIntermittency
