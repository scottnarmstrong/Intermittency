module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import Homogenization.Book.Ch05.Theorems.Section53.JUpperBoundWeakNorms.Additivity.AnalyticInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The cell mass in the conditional estimate

Bounding the (L^1) mass of the function minus its cell constant by the oscillation on
a containing cube, as used in AZ 13:306.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open Homogenization.Book.Ch05.Section53.JUpperBoundWeakNorms
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Subtracting the mean on the cell gives a mass on any subregion of that cell bounded by
the scaled oscillation on a containing cube. -/
theorem oneShell_integral_abs_sub_average_le {d : ℕ} {x : Vec d} {l : ℤ}
    {A E : Set (Vec d)} (hAE : A ⊆ E) (hEQ : E ⊆ cube x l)
    {φ : Vec d → ℝ} (hφ : MemLp φ 2 (volume.restrict (cube x l))) :
    ∫ p in A, |φ p - volumeAverage E φ| ≤
      (volume (cube x l)).toReal * ((3 : ℝ) ^ l * cubeOscillation (cube x l) l φ) := by
  let Q := cube x l
  let m := volumeAverage Q φ
  let c := volumeAverage E φ
  have hQ0 : 0 < (volume Q).toReal := ENNReal.toReal_pos (volume_cube_pos x l).ne'
    (volume_cube_lt_top x l).ne
  have hQfin : volume Q ≠ ∞ := (volume_cube_lt_top x l).ne
  have hEfin : volume E ≠ ∞ := ne_top_of_le_ne_top hQfin (measure_mono hEQ)
  have hAfin : volume A ≠ ∞ := ne_top_of_le_ne_top hEfin (measure_mono hAE)
  have hμA : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAfin
  have hμE : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hEfin
  have hμQ : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin
  have hQnorm : 0 ≤ (3 : ℝ) ^ l * cubeOscillation Q l φ := by
    rw [cubeOscillation, zpow_neg, mul_inv_cancel_left₀ (zpow_ne_zero _ three_ne_zero)]
    exact normalizedL2On_nonneg _ _
  by_cases he : volume E = 0
  · have ha : volume A = 0 := le_antisymm ((measure_mono hAE).trans_eq he) zero_le
    rw [Measure.restrict_eq_zero.2 ha, integral_zero_measure]
    exact mul_nonneg hQ0.le hQnorm
  have hE0 := ENNReal.toReal_pos he hEfin
  have hφE := hφ.mono_measure (Measure.restrict_mono hEQ le_rfl)
  have hs : (∫ p in E, (φ p - c) ^ 2) ≤ ∫ p in E, (φ p - m) ^ 2 := by
    have hh := AnomalousScaling.TwoLevel.chain_sq_split hEfin hE0 hφE m
    change volumeAverage E (fun p ↦ (φ p - m) ^ 2) =
      volumeAverage E (fun p ↦ (φ p - c) ^ 2) + (c - m) ^ 2 at hh
    have h := le_add_of_nonneg_right (a := volumeAverage E (fun p ↦ (φ p - c) ^ 2))
      (sq_nonneg (c - m))
    rw [← hh] at h
    simp only [volumeAverage] at h
    exact le_of_mul_le_mul_left h (inv_pos.2 hE0)
  have hA2 : (∫ p in A, (φ p - c) ^ 2) ≤ ∫ p in Q, (φ p - m) ^ 2 := by
    have hc := (hφE.sub (memLp_const c)).integrable_sq
    have hm := (hφ.sub (memLp_const m)).integrable_sq
    refine (setIntegral_mono_set hc (.of_forall fun _ ↦ sq_nonneg _) hAE.eventuallyLE).trans ?_
    exact hs.trans (setIntegral_mono_set hm (.of_forall fun _ ↦ sq_nonneg _) hEQ.eventuallyLE)
  have hC : Integrable (fun p ↦ |φ p - c| ^ 2) (volume.restrict A) := by
    rw [show (fun p ↦ |φ p - c| ^ 2) = (fun p ↦ (φ p - c) ^ 2) from
      funext fun _ ↦ sq_abs _]
    exact ((hφE.mono_measure (Measure.restrict_mono hAE le_rfl)).sub (memLp_const c)).integrable_sq
  have habs : (∫ p in A, |φ p - c|) ≤
      √(∫ p in A, (φ p - c) ^ 2) * √((volume A).toReal) := by
    have h := integral_mul_le_sqrt_integral_sq_mul_sqrt_integral_sq_of_ae_nonneg
      (μ := volume.restrict A) hC (integrable_const ((1 : ℝ) ^ 2))
      (.of_forall fun p ↦ abs_nonneg (φ p - c)) (.of_forall fun _ ↦ zero_le_one)
    simpa only [mul_one, sq_abs, one_pow, integral_const, smul_eq_mul, measureReal_def,
      Measure.restrict_apply_univ] using h
  have hvol : (volume A).toReal ≤ (volume Q).toReal :=
    ENNReal.toReal_mono hQfin (measure_mono (hAE.trans hEQ))
  have hnorm : (3 : ℝ) ^ l * cubeOscillation Q l φ =
      normalizedL2On Q (fun p ↦ φ p - m) := by
    rw [cubeOscillation, zpow_neg, mul_inv_cancel_left₀ (zpow_ne_zero _ three_ne_zero)]
  refine habs.trans ((mul_le_mul (Real.sqrt_le_sqrt hA2) (Real.sqrt_le_sqrt hvol)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [hnorm, normalizedL2On, volumeAverage, Real.sqrt_mul (inv_nonneg.2 hQ0.le), Real.sqrt_inv]
  have hmul : (volume Q).toReal * (√((volume Q).toReal))⁻¹ = √((volume Q).toReal) := by
    nth_rw 1 [← Real.mul_self_sqrt hQ0.le]
    rw [mul_inv_cancel_right₀ (Real.sqrt_pos.2 hQ0).ne']
  rw [← mul_assoc, hmul, mul_comm]

end AnomalousScaling.FirstOrder
