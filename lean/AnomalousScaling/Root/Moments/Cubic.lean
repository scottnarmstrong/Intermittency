module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnomalousScaling.Root.Moments.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Moments of the smooth perturbation polynomial -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

/-- At moment orders with qγ ≤ 1, the perturbation polynomial has the same order as
its nonnegative input, using the input moments at q and 3q. -/
theorem rootMoment_cubic_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ≥0∞} (hY : Measurable Y) {q γ A : ℝ} (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hqγ : q * γ ≤ 1)
    (h₁ : eLpNorm Y (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * Real.sqrt (q * γ)))
    (h₃ : eLpNorm Y (ENNReal.ofReal (3 * q)) μ ≤ ENNReal.ofReal (A * Real.sqrt (3 * q * γ))) :
    eLpNorm (fun ω ↦ (1 + Y ω) ^ 2 * Y ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (4 * (A + 8 * A ^ 3) * Real.sqrt (q * γ)) := by
  have hq0 := zero_lt_one.trans_le hq
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hpoly (y : ℝ≥0∞) : (1 + y) ^ 2 * y ≤ 4 * (y + y ^ 3) := by
    rcases le_total y 1 with h | h
    · have h2 : (1 + y) ≤ 2 := by simpa only [one_add_one_eq_two] using add_le_add_right h 1
      calc
        _ ≤ 2 ^ 2 * y := mul_le_mul_left (pow_le_pow_left' h2 2) _
        _ = 4 * y := by norm_num
        _ ≤ _ := mul_le_mul_right (le_add_of_nonneg_right bot_le) _
    · have h2 : (1 + y) ≤ 2 * y := by rw [two_mul]; exact add_le_add_left h y
      calc
        _ ≤ (2 * y) ^ 2 * y := mul_le_mul_left (pow_le_pow_left' h2 2) _
        _ = 4 * y ^ 3 := by rw [mul_pow]; norm_num; rw [mul_assoc, ← pow_succ]
        _ ≤ _ := mul_le_mul_right (le_add_of_nonneg_left bot_le) _
  let Y₃ : Ω → ℝ≥0∞ := fun ω ↦ Y ω ^ 3
  have hY₃ : Measurable Y₃ := hY.pow_const _
  have hpow : eLpNorm Y₃ (ENNReal.ofReal q) μ = eLpNorm Y (ENNReal.ofReal (3 * q)) μ ^ 3 := by
    have he (z : ℝ≥0∞) : z ^ (3 : ℝ) = z ^ (3 : ℕ) := ENNReal.rpow_natCast z 3
    simpa only [Y₃, enorm_eq_self, he,
      ← ENNReal.ofReal_mul hq0.le, mul_comm q (3 : ℝ)] using
      eLpNorm_enorm_rpow (μ := μ) (p := ENNReal.ofReal q) Y hY.aestronglyMeasurable
        (by norm_num : (0 : ℝ) < 3)
  have hc : eLpNorm Y₃ (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (8 * A ^ 3 * Real.sqrt (q * γ)) := by
    rw [hpow]
    refine (pow_le_pow_left' h₃ 3).trans ?_
    have hsq : 0 ≤ Real.sqrt (q * γ) := Real.sqrt_nonneg _
    have hs3 : Real.sqrt (3 * q * γ) ≤ 2 * Real.sqrt (q * γ) := by
      rw [show 3 * q * γ = 3 * (q * γ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_left (by norm_num) |>.2 (by norm_num)) hsq
    rw [← ENNReal.rpow_natCast _ 3, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.rpow_natCast]
    apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs3 hA) _).trans ?_
    have hs1 := Real.sqrt_le_one.mpr hqγ
    have hs' := mul_le_mul_of_nonneg_right
      (pow_le_one₀ hsq hs1 (n := 2)) hsq
    have hs'' : Real.sqrt (q * γ) ^ 3 ≤ Real.sqrt (q * γ) := by
      simpa only [pow_succ _ 2, one_mul] using hs'
    rw [mul_pow, mul_pow]
    norm_num
    calc
      _ = (8 * A ^ 3) * Real.sqrt (q * γ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs'' (by positivity)
  have hFn : Measurable (fun ω ↦ (1 + Y ω) ^ 2 * Y ω) :=
    ((measurable_const.add hY).pow_const (2 : ℕ)).mul hY
  have hmono := eLpNorm_mono_enorm (μ := μ) (p := ENNReal.ofReal q)
    (g := fun ω ↦ 4 * (Y + Y₃) ω) hFn.aestronglyMeasurable
    (fun ω ↦ by simpa only [enorm_eq_self, Pi.add_apply] using hpoly (Y ω))
  refine hmono.trans ?_
  rw [rootMoment_const_mul (hY.add hY₃) hq0]
  refine (mul_le_mul_right (eLpNorm_add_le hp) _).trans
    ((mul_le_mul_right (add_le_add h₁ hc) _).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end AnomalousScaling.Root
