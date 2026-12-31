module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Moments of a finite maximum

Adapted from `AnomalousScaling/Root/Moments/Maximum.lean`. Here the count and the two moment orders
are kept exact. -/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.Prelim

/-- Equation (2.4). The moment of the maximum is bounded by the sum of higher moments, which is in
turn bounded by the count times the maximum higher moment. -/
theorem moment_iSup_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ} {t q : ℝ} (hq : 1 ≤ q) (hqt : q ≤ t)
    (W : Fin M → Ω → ℝ≥0∞) (hW : ∀ i, Measurable (W i)) :
    (∫⁻ ω, (⨆ i, W i ω) ^ q ∂μ) ^ (1 / q) ≤
        (∑ i, ∫⁻ ω, W i ω ^ t ∂μ) ^ (1 / t) ∧
      (∑ i, ∫⁻ ω, W i ω ^ t ∂μ) ^ (1 / t) ≤
        (M : ℝ≥0∞) ^ (1 / t) * (⨆ i, (∫⁻ ω, W i ω ^ t ∂μ) ^ (1 / t)) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have ht0 : 0 < t := hq0.trans_le hqt
  have hnorm (X : Ω → ℝ≥0∞) (hX : Measurable X) {p : ℝ} (hp : 0 < p) :
      eLpNorm X (ENNReal.ofReal p) μ = (∫⁻ ω, X ω ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top
      hX.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    simp only [enorm_eq_self]
  constructor
  · have hm := Measurable.iSup hW
    have h := eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ ⨆ i, W i ω)
      (μ := μ) (ENNReal.ofReal_le_ofReal hqt)
    rw [hnorm _ hm hq0, hnorm _ hm ht0] at h
    refine h.trans (ENNReal.rpow_le_rpow ?_ (by positivity))
    calc
      _ ≤ ∫⁻ ω, ∑ i, W i ω ^ t ∂μ := by
        apply lintegral_mono fun ω ↦ ?_
        rcases isEmpty_or_nonempty (Fin M) with hM | hM
        · simp [ENNReal.zero_rpow_of_pos ht0]
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ W i ω)
        rw [← hi]
        exact Finset.single_le_sum (f := fun i ↦ W i ω ^ t) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)
      _ = _ := lintegral_finsetSum _ fun i _ ↦ (hW i).pow_const _
  · let K : ℝ≥0∞ := ⨆ i, (∫⁻ ω, W i ω ^ t ∂μ) ^ (1 / t)
    have hK (i : Fin M) : (∫⁻ ω, W i ω ^ t ∂μ) ≤ K ^ t := by
      have h := ENNReal.rpow_le_rpow (le_iSup (fun i ↦
        (∫⁻ ω, W i ω ^ t ∂μ) ^ (1 / t)) i) ht0.le
      simpa only [K, one_div, ENNReal.rpow_inv_rpow ht0.ne'] using h
    have hsum : (∑ i, ∫⁻ ω, W i ω ^ t ∂μ) ≤ (M : ℝ≥0∞) * K ^ t := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
        Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hK i
    refine (ENNReal.rpow_le_rpow hsum (by positivity : 0 ≤ 1 / t)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv ht0.ne']
    simp only [K, one_div]

end AZCondensed.Prelim
