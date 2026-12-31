module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sub-Gaussian bounds on spatial averages

A uniform bound at every spatial point passes to a normalized spatial
average by Jensen's inequality and Tonelli's theorem. This applies both
to the one-shell point bound and to the one-shell increment bound.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

/-- Integrating a jointly measurable field against a probability measure
preserves a uniform sub-Gaussian bound on its sections. -/
theorem psi2Norm_spatialAverage_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : Ω × X → ℝ} (hF : Measurable F) (hint : ∀ ω, Integrable (fun x ↦ F (ω, x)) ν)
    {b : ℝ} (hb : 0 ≤ b) (hψ : ∀ x, psi2Norm (fun ω ↦ F (ω, x)) μ ≤ ENNReal.ofReal b) :
    psi2Norm (fun ω ↦ ∫ x, F (ω, x) ∂ν) μ ≤ ENNReal.ofReal b := by
  rw [← add_zero b]
  refine le_ofReal_of_forall_pos (f := fun ε ↦ b + ε) (by fun_prop) fun ε hε ↦ ?_
  let t := b + ε
  have ht : 0 < t := by dsimp [t]; positivity
  let G (u : ℝ) := Real.exp ((u / t) ^ 2)
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hG0 (u : ℝ) : 0 ≤ G u := Real.exp_nonneg _
  have hconv : ConvexOn ℝ Set.univ G := by
    have hs : ConvexOn ℝ Set.univ (fun u : ℝ ↦ (u / t) ^ 2) := by
      let L : ℝ →ₗ[ℝ] ℝ := t⁻¹ • LinearMap.id
      have hL : (fun u : ℝ ↦ (u / t) ^ 2) = (fun u : ℝ ↦ u ^ 2) ∘ L := by
        funext u
        simp only [L, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
          smul_eq_mul, div_eq_mul_inv, mul_comm t⁻¹]
      rw [hL, ← Set.preimage_univ (f := L)]
      exact ((show Even 2 by decide).convexOn_pow (𝕜 := ℝ)).comp_linearMap L
    refine ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ ?_⟩
    exact (Real.exp_le_exp.mpr (hs.2 hu hv ha hb hab)).trans
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  let H (z : Ω × X) := ENNReal.ofReal (G (F z))
  have hH : Measurable H := (hG.measurable.comp hF).ennreal_ofReal
  have hbound (x : X) : ∫⁻ ω, H (ω, x) ∂μ ≤ 2 := by
    have hsec : Measurable (fun ω ↦ F (ω, x)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have h := lintegral_exp_sq_le_two_of_le hsec.aestronglyMeasurable ht
      ((hψ x).trans (ENNReal.ofReal_le_ofReal (by dsimp [t]; linarith)))
    simpa only [H, G, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_pow, sq_abs] using h
  have hprod : ∫⁻ z, H z ∂μ.prod ν ≤ 2 := by
    rw [lintegral_prod_symm' _ hH]
    exact (lintegral_mono hbound).trans_eq (by simp)
  have hGF : Integrable (G ∘ F) (μ.prod ν) :=
    ⟨(hG.measurable.comp hF).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ hG0 (F z))).2
        (hprod.trans_lt (by norm_num))⟩
  have hJ : ∀ᵐ ω ∂μ, ENNReal.ofReal (G (∫ x, F (ω, x) ∂ν)) ≤ ∫⁻ x, H (ω, x) ∂ν := by
    filter_upwards [hGF.prod_right_ae] with ω hω
    have h := hconv.map_integral_le hG.continuousOn isClosed_univ
      (.of_forall fun _ ↦ Set.mem_univ _) (hint ω) hω
    exact (ENNReal.ofReal_le_ofReal h).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hω (.of_forall fun x ↦ hG0 (F (ω, x))))
  refine psi2Norm_le_of_lintegral_le ht ?_
  simpa only [G, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_pow, sq_abs] using
    (lintegral_mono_ae hJ).trans ((lintegral_prod _ hH.aemeasurable).symm.le.trans hprod)

end AnomalousScaling.Fresh
