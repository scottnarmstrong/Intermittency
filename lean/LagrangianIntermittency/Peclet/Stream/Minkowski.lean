module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import AnomalousScaling.SecondOrder.Slopes.Conditional

/-!
# Minkowski's inequality for a countable sum of `[0, ∞]`-valued functions

`‖∑' r, F r‖_{L^q} ≤ ∑' r, ‖F r‖_{L^q}` for measurable `F r : Ω → ℝ≥0∞` and `q ≥ 1`
(partial sums and monotone convergence).
-/

public section

open MeasureTheory AnomalousScaling.SecondOrder
open scoped ENNReal

namespace LagrangianIntermittency

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Constants come out of the `L^q` norm. -/
theorem listream_eLpNorm_const_mul {q : ℝ} (hq0 : 0 < q) (c : ℝ≥0∞) {f : Ω → ℝ≥0∞}
    (hf : Measurable f) :
    eLpNorm (fun ω ↦ c * f ω) (ENNReal.ofReal q) μ = c * eLpNorm f (ENNReal.ofReal q) μ := by
  rw [so_eLpNorm_ofReal (hf.const_mul c).aemeasurable hq0, so_eLpNorm_ofReal hf.aemeasurable hq0]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  rw [lintegral_const_mul _ (hf.pow_const q), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- Minkowski's inequality for a countable sum of nonnegative extended functions. -/
theorem listream_eLpNorm_tsum_le {q : ℝ} (hq : 1 ≤ q) {F : ℕ → Ω → ℝ≥0∞}
    (hF : ∀ r, Measurable (F r)) :
    eLpNorm (fun ω ↦ ∑' r, F r ω) (ENNReal.ofReal q) μ ≤ ∑' r, eLpNorm (F r) (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have hnorm : ∀ f : Ω → ℝ≥0∞, Measurable f →
      eLpNorm f (ENNReal.ofReal q) μ = (∫⁻ ω, f ω ^ q ∂μ) ^ (1 / q) := fun f hf ↦
    so_eLpNorm_ofReal hf.aemeasurable hq0
  set T := ∑' r, eLpNorm (F r) (ENNReal.ofReal q) μ with hT
  let S : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∑ r ∈ Finset.range n, F r ω
  have hS : ∀ n, Measurable (S n) := fun n ↦ Finset.measurable_fun_sum _ fun r _ ↦ hF r
  have hmono : Monotone fun n ω ↦ S n ω ^ q := fun n m h ω ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono h)) hq0.le
  have hsup : ∀ ω, (∑' r, F r ω) ^ q = ⨆ n, S n ω ^ q := fun ω ↦ by
    rw [ENNReal.tsum_eq_iSup_nat, ← ENNReal.orderIsoRpow_apply q hq0,
      (ENNReal.orderIsoRpow q hq0).map_iSup]
    simp only [ENNReal.orderIsoRpow_apply, S]
  have hSn : ∀ n, ∫⁻ ω, S n ω ^ q ∂μ ≤ T ^ q := fun n ↦ by
    have h1 : eLpNorm (S n) (ENNReal.ofReal q) μ ≤ T := by
      calc eLpNorm (S n) (ENNReal.ofReal q) μ
          = eLpNorm (∑ r ∈ Finset.range n, F r) (ENNReal.ofReal q) μ := by
            congr 1; funext ω; simp [S]
        _ ≤ ∑ r ∈ Finset.range n, eLpNorm (F r) (ENNReal.ofReal q) μ :=
            eLpNorm_sum_le hp
        _ ≤ T := ENNReal.sum_le_tsum _
    rw [hnorm _ (hS n)] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hq0.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one] at h2
  have hmeas : Measurable fun ω ↦ ∑' r, F r ω := by
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun r _ ↦ hF r
  rw [hnorm _ hmeas]
  have hint : ∫⁻ ω, (∑' r, F r ω) ^ q ∂μ ≤ T ^ q := by
    simp_rw [hsup]
    rw [lintegral_iSup (fun n ↦ (hS n).pow_const q) hmono]
    exact iSup_le hSn
  calc (∫⁻ ω, (∑' r, F r ω) ^ q ∂μ) ^ (1 / q) ≤ (T ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = T := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end LagrangianIntermittency
