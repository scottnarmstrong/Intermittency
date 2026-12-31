module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder's inequality for the chain coefficients

The finite-product estimate used in AZ, sections/07-root.tex:445.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace AnomalousScaling.Root

/-- A product of finitely many functions uses the common Hölder order
equal to the number of factors times the output order. -/
theorem count_chain_eLpNorm_prod_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : Finset ι) {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i ∈ S, Measurable (f i)) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ ∏ i ∈ S, f i ω) (ENNReal.ofReal q) μ ≤
      ∏ i ∈ S, eLpNorm (f i) (ENNReal.ofReal ((S.card : ℝ) * q)) μ := by
  classical
  by_cases hempty : S = ∅
  · subst S
    simp [eLpNorm_const (1 : ℝ≥0∞) (ENNReal.ofReal_pos.2 hq).ne' (NeZero.ne μ)]
  let n : ℝ := S.card
  have hn : 0 < n := by
    change (0 : ℝ) < (S.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  have hnq := mul_pos hn hq
  have hp : ∑ _ ∈ S, n⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) S
    (f := fun i ω ↦ f i ω ^ (n * q))
    (fun i hi ↦ ((hf i hi).pow_const _).aemeasurable) hp (fun _ _ ↦ inv_nonneg.2 hn.le)
  have hscale (x : ℝ≥0∞) : (x ^ (n * q)) ^ n⁻¹ = x ^ q := by
    rw [← ENNReal.rpow_mul, mul_comm n q, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  simp only [hscale] at h
  have hfprod : Measurable (fun ω ↦ ∏ i ∈ S, f i ω) := S.measurable_fun_prod hf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top hfprod.aestronglyMeasurable]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hq.le]
  simp_rw [← ENNReal.prod_rpow_of_nonneg hq.le]
  refine (ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / q)).trans_eq ?_
  rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hnq).ne'
      ENNReal.ofReal_ne_top (hf i hi).aestronglyMeasurable]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hnq.le, one_div, ← ENNReal.rpow_mul, mul_inv_rev,
    mul_comm q⁻¹]

end AnomalousScaling.Root
