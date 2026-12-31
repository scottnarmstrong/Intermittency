module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Moments of a maximum over the cubes at one scale -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

/-- Conversion of an upper moment bound for a nonnegative measurable variable. -/
theorem rootMoment_lp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {q : ℝ} (hq : 0 < q) {K : ℝ≥0∞}
    (h : ∫⁻ ω, X ω ^ q ∂μ ≤ K ^ q) :
    eLpNorm X (ENNReal.ofReal q) μ ≤ K := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq]) ENNReal.ofReal_ne_top
    hX.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simpa only [enorm_eq_self, one_div, ENNReal.rpow_rpow_inv hq.ne'] using
    ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq.le)

/-- The maximum estimate at 07:239, with the enlarged order kept explicit. -/
theorem rootMoment_iSup_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ≥0∞}
    {q r : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r) (hlog : Real.logb 3 (Fintype.card ι) ≤ r)
    (hX : ∀ i, Measurable (X i)) {K : ℝ≥0∞}
    (h : ∀ i, ∫⁻ ω, X i ω ^ r ∂μ ≤ K ^ r) :
    eLpNorm (fun ω ↦ ⨆ i, X i ω) (ENNReal.ofReal q) μ ≤ 3 * K := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let N := Fintype.card ι
  have hr : 0 < r := zero_lt_one.trans_le (hq.trans hqr)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcount : (N : ℝ≥0∞) ≤ 3 ^ r := by
    have hreal : (N : ℝ) ≤ (3 : ℝ) ^ r :=
      (Real.logb_le_iff_le_rpow (by norm_num) hN).1 hlog
    calc
      _ = ENNReal.ofReal (N : ℝ) := by rw [ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ r) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
        simpa only [ENNReal.ofReal_ofNat] using
          (ENNReal.ofReal_rpow_of_nonneg (x := (3 : ℝ)) (by norm_num) hr.le).symm
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqr)).trans
    (rootMoment_lp_le (Measurable.iSup hX) hr ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  calc
    _ ≤ ∫⁻ ω, ∑ i, X i ω ^ r ∂μ := by
      apply lintegral_mono fun ω ↦ ?_
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ X i ω)
      rw [← hi]
      exact Finset.single_le_sum (f := fun i ↦ X i ω ^ r) (fun _ _ ↦ zero_le)
        (Finset.mem_univ i)
    _ = ∑ i, ∫⁻ ω, X i ω ^ r ∂μ := lintegral_finsetSum _ fun i _ ↦ (hX i).pow_const _
    _ ≤ ∑ _ : ι, K ^ r := Finset.sum_le_sum fun i _ ↦ h i
    _ = N * K ^ r := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left hcount _

end AnomalousScaling.Root
