module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnomalousScaling.Root.Moments.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The polynomial coefficients in the near-root expansion -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

/-- A common bound for the coefficients of the three positive degrees. -/
theorem rootCubic_bound (X E : ℝ≥0∞) :
    (1 + X) * (1 + X + E) ^ 2 * (X + E) ≤
      (1 + X) ^ 3 * X + 3 * (1 + X) ^ 3 * (E + E ^ 2 + E ^ 3) := by
  let a := 1 + X
  have ha : 1 ≤ a := le_add_of_nonneg_right bot_le
  have hX : X ≤ a := le_add_of_nonneg_left bot_le
  have ha₂ : a ^ 2 ≤ a ^ 3 := pow_le_pow_right' ha (by decide)
  have ha₁ : a ≤ a ^ 3 := by simpa only [pow_one] using pow_le_pow_right' ha (show 1 ≤ 3 by decide)
  change a * (a + E) ^ 2 * (X + E) ≤ _
  calc
    _ = a ^ 3 * X + (a ^ 3 + 2 * a ^ 2 * X) * E +
        (2 * a ^ 2 + a * X) * E ^ 2 + a * E ^ 3 := by ring
    _ ≤ a ^ 3 * X + (3 * a ^ 3) * E + (3 * a ^ 3) * E ^ 2 + (3 * a ^ 3) * E ^ 3 := by
      have h₁ : a ^ 3 + 2 * a ^ 2 * X ≤ 3 * a ^ 3 := calc
        _ ≤ a ^ 3 + 2 * a ^ 2 * a := add_le_add_right (mul_le_mul_right hX _) _
        _ = _ := by ring
      have h₂ : 2 * a ^ 2 + a * X ≤ 3 * a ^ 3 := calc
        _ ≤ 2 * a ^ 2 + a * a := add_le_add_right (mul_le_mul_right hX _) _
        _ = 3 * a ^ 2 := by ring
        _ ≤ _ := mul_le_mul_right ha₂ _
      have h₃ : a ≤ 3 * a ^ 3 := ha₁.trans (le_mul_of_one_le_left' (by norm_num))
      exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_left h₁ _)) (mul_le_mul_left h₂ _))
        (mul_le_mul_left h₃ _)
    _ = _ := by ring

/-- If X has moments of order A√(qγ), the coefficient of degree zero has order
A⁴√(qγ), and the other coefficients have order A⁴. -/
theorem rootCubic_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    {A γ q : ℝ} (hA : 1 ≤ A) (hq : 1 ≤ q) (hqγ : q * γ ≤ 1)
    (h₁ : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * Real.sqrt (q * γ)))
    (h₄ : eLpNorm X (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (A * Real.sqrt (4 * q * γ))) :
    eLpNorm (fun ω ↦ (1 + X ω) ^ 3 * X ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (136 * A ^ 4 * Real.sqrt (q * γ)) ∧
    eLpNorm (fun ω ↦ (1 + X ω) ^ 3) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (136 * A ^ 4) := by
  have hq0 := zero_lt_one.trans_le hq
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  let Y : Ω → ℝ≥0∞ := fun ω ↦ X ω ^ 4
  have hY : Measurable Y := hX.pow_const _
  have hpow : eLpNorm Y (ENNReal.ofReal q) μ = eLpNorm X (ENNReal.ofReal (4 * q)) μ ^ 4 := by
    have he (z : ℝ≥0∞) : z ^ (4 : ℝ) = z ^ (4 : ℕ) := ENNReal.rpow_natCast z 4
    simpa only [Y, enorm_eq_self, he, ← ENNReal.ofReal_mul hq0.le, mul_comm q (4 : ℝ)] using
      eLpNorm_enorm_rpow (μ := μ) (p := ENNReal.ofReal q) X hX.aestronglyMeasurable
        (by norm_num : (0 : ℝ) < 4)
  have hS0 : 0 ≤ Real.sqrt (q * γ) := Real.sqrt_nonneg _
  have hS1 : Real.sqrt (q * γ) ≤ 1 := Real.sqrt_le_one.2 hqγ
  have hYbound : eLpNorm Y (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (16 * A ^ 4 * Real.sqrt (q * γ)) := by
    rw [hpow]
    refine (pow_le_pow_left' h₄ 4).trans ?_
    rw [show 4 * q * γ = 4 * (q * γ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← ENNReal.rpow_natCast _ 4,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hS4 : Real.sqrt (q * γ) ^ 4 ≤ Real.sqrt (q * γ) := by
      simpa only [pow_succ _ 3, one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ hS0 hS1 (n := 3)) hS0
    calc
      _ = 16 * A ^ 4 * (Real.sqrt (q * γ)) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hS4 (by positivity)
  have hbound (x : ℝ≥0∞) :
      (1 + x) ^ 3 * x ≤ 8 * (x + x ^ 4) ∧ (1 + x) ^ 3 ≤ 8 * (1 + x ^ 4) := by
    rcases le_total x 1 with h | h
    · have h2 : (1 + x) ≤ 2 := by simpa only [one_add_one_eq_two] using add_le_add_right h 1
      have h3 : (1 + x) ^ 3 ≤ 8 := (pow_le_pow_left' h2 3).trans_eq (by norm_num)
      exact ⟨(mul_le_mul_left h3 x).trans (mul_le_mul_right (le_add_of_nonneg_right bot_le) 8),
        h3.trans (le_mul_of_one_le_right' (le_add_of_nonneg_right bot_le))⟩
    · have h2 : (1 + x) ≤ 2 * x := by rw [two_mul]; exact add_le_add_left h x
      have h3 : (1 + x) ^ 3 ≤ 8 * x ^ 3 := (pow_le_pow_left' h2 3).trans_eq (by ring)
      refine ⟨(mul_le_mul_left h3 x).trans ?_, h3.trans ?_⟩
      · rw [mul_assoc, ← pow_succ]
        exact mul_le_mul_right (le_add_of_nonneg_left bot_le) 8
      · exact mul_le_mul_right ((pow_le_pow_right' h (show 3 ≤ 4 by decide)).trans
          (le_add_of_nonneg_left bot_le)) 8
  have hA4 : A ≤ A ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hA (show 1 ≤ 4 by decide)
  have hm : Measurable (fun ω ↦ (1 + X ω) ^ 3) :=
    (measurable_const.add hX).pow_const (3 : ℕ)
  let one : Ω → ℝ≥0∞ := fun _ ↦ 1
  constructor
  · have h := eLpNorm_mono_enorm (f := fun ω ↦ (1 + X ω) ^ 3 * X ω)
      (g := fun ω ↦ 8 * (X + Y) ω) (μ := μ) (p := ENNReal.ofReal q)
      (hm.mul hX).aestronglyMeasurable
      (fun ω ↦ by simpa only [enorm_eq_self, Pi.add_apply] using (hbound (X ω)).1)
    refine h.trans ?_
    rw [rootMoment_const_mul (hX.add hY) hq0]
    refine (mul_le_mul_right (eLpNorm_add_le hp) _).trans
      ((mul_le_mul_right (add_le_add h₁ hYbound) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_right hA4 hS0])
  · have h := eLpNorm_mono_enorm (g := fun ω ↦ 8 * (one + Y) ω) (μ := μ) (p := ENNReal.ofReal q)
      hm.aestronglyMeasurable (fun ω ↦ by simpa only [enorm_eq_self, Pi.add_apply, one] using (hbound (X ω)).2)
    refine h.trans ?_
    have hmone : Measurable one := measurable_const
    rw [rootMoment_const_mul (hmone.add hY) hq0]
    have hconst : eLpNorm one (ENNReal.ofReal q) μ = 1 := by
      change eLpNorm (fun _ : Ω ↦ (1 : ℝ≥0∞)) (ENNReal.ofReal q) μ = 1
      rw [eLpNorm_const' _ (by simp [hq0]) ENNReal.ofReal_ne_top, measure_univ]
      simp
    refine (mul_le_mul_right (eLpNorm_add_le hp) _).trans
      ((mul_le_mul_right (add_le_add hconst.le hYbound) _).trans ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hA' : 1 ≤ A ^ 4 := hA.trans hA4
    nlinarith only [hA', mul_le_mul_of_nonneg_left hS1 (show 0 ≤ A ^ 4 by positivity)]

end AnomalousScaling.Root
