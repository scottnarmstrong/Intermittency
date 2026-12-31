module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Comparison of squared moments

The second-moment transfer used in the one-shell covariance argument. -/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.Fresh.Covariance

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}

/-- The difference of squared norm expectations is bounded by the sum of L²
norms times the L² error. -/
theorem abs_integral_norm_sq_sub_le {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |(∫ ω, ‖f ω‖ ^ 2 ∂μ) - ∫ ω, ‖g ω‖ ^ 2 ∂μ| ≤
      (lpNorm f 2 μ + lpNorm g 2 μ) * lpNorm (f - g) 2 μ := by
  have hnorm {h : Ω → E} (hh : MemLp h 2 μ) :
      (∫ ω, ‖h ω‖ ^ 2 ∂μ) = lpNorm h 2 μ ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hh.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_natCast]
    rw [← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    have hi : 0 ≤ ∫ ω, ‖h ω‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg ‖h ω‖
    exact (Real.sq_sqrt hi).symm
  rw [hnorm hf, hnorm hg, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  have h₁ := lpNorm_le_lpNorm_add_lpNorm_sub' hg (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (f := f)
  have h₂ := lpNorm_le_lpNorm_add_lpNorm_sub hf (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (f := g)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The squared-moment comparison is preserved by a linear contraction. -/
theorem abs_integral_norm_sq_sub_le_of_contraction
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hT : ∀ a, ‖T a‖ ≤ ‖a‖)
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |(∫ ω, ‖T (f ω)‖ ^ 2 ∂μ) - ∫ ω, ‖T (g ω)‖ ^ 2 ∂μ| ≤
      (lpNorm f 2 μ + lpNorm g 2 μ) * lpNorm (f - g) 2 μ := by
  have hb {u : Ω → E} (hu : MemLp u 2 μ) :
      lpNorm (T ∘ u) 2 μ ≤ lpNorm u 2 μ :=
    (lpNorm_mono_real hu.norm (fun ω ↦ hT (u ω))).trans_eq
      (lpNorm_norm hu.aestronglyMeasurable 2)
  have he : T ∘ f - T ∘ g = T ∘ (f - g) := funext fun ω ↦ (map_sub T (f ω) (g ω)).symm
  have h := abs_integral_norm_sq_sub_le (T.comp_memLp' hf) (T.comp_memLp' hg)
  rw [he] at h
  exact h.trans (mul_le_mul (add_le_add (hb hf) (hb hg)) (hb (hf.sub hg))
    lpNorm_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg))

private theorem covariance_eLpNorm_two_eq {f : Ω → E}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  norm_num

/-- A spatial probability average preserves a uniform L² bound on the
pointwise random field. -/
theorem eLpNorm_integral_le_of_uniform_bound
    {X : Type*} [MeasurableSpace X] [NormedSpace ℝ E] [SFinite μ]
    {ν : Measure X} [IsProbabilityMeasure ν] {F : Ω → X → E}
    (hF : StronglyMeasurable (Function.uncurry F)) {B : ℝ≥0∞}
    (h : ∀ᵐ x ∂ν, eLpNorm (fun ω ↦ F ω x) 2 μ ≤ B) :
    eLpNorm (fun ω ↦ ∫ x, F ω x ∂ν) 2 μ ≤ B := by
  have hrpow (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hj (ω : Ω) : ‖∫ x, F ω x ∂ν‖ₑ ^ (2 : ℝ) ≤ ∫⁻ x, ‖F ω x‖ₑ ^ (2 : ℝ) ∂ν := by
    have hm : StronglyMeasurable (F ω) := hF.comp_measurable (measurable_const.prodMk measurable_id)
    have hcomp := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := F ω)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable,
      covariance_eLpNorm_two_eq hm.aestronglyMeasurable] at hcomp
    simpa only [hrpow] using ENNReal.rpow_le_rpow
      ((enorm_integral_le_lintegral_enorm (F ω)).trans hcomp) (by norm_num : (0 : ℝ) ≤ 2)
  have hpow : (∫⁻ ω, ‖∫ x, F ω x ∂ν‖ₑ ^ (2 : ℝ) ∂μ) ≤ B ^ (2 : ℝ) := by
    calc
      _ ≤ ∫⁻ ω, ∫⁻ x, ‖F ω x‖ₑ ^ (2 : ℝ) ∂ν ∂μ := lintegral_mono hj
      _ = ∫⁻ x, ∫⁻ ω, ‖F ω x‖ₑ ^ (2 : ℝ) ∂μ ∂ν :=
        lintegral_lintegral_swap (hF.enorm.pow_const _).aemeasurable
      _ ≤ ∫⁻ _ : X, B ^ (2 : ℝ) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [h] with x hx
        have hm : StronglyMeasurable (fun ω ↦ F ω x) :=
          hF.comp_measurable (measurable_id.prodMk measurable_const)
        rw [covariance_eLpNorm_two_eq hm.aestronglyMeasurable] at hx
        simpa only [hrpow] using ENNReal.rpow_le_rpow hx (by norm_num : (0 : ℝ) ≤ 2)
      _ = B ^ (2 : ℝ) := by simp
  have hm : AEStronglyMeasurable (fun ω ↦ ∫ x, F ω x ∂ν) μ :=
    (hF.integral_prod_right (f := F)).aestronglyMeasurable
  rw [covariance_eLpNorm_two_eq hm]
  refine (ENNReal.rpow_le_rpow hpow (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

end AZCondensed.Fresh.Covariance
