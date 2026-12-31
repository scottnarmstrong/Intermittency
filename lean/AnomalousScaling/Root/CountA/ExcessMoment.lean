module

public import AnomalousScaling.Prelim.Count.ExcessMoment
import Mathlib.Tactic.Ring

/-!
# Exponential moments with a shifted tail

For the far count in `sections/07-root.tex:409–411`, absorb the prefactor in
the tail bound by translating the excess before integrating its tail.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

/-- Integrating an exponential tail with prefactor `A ≥ 1` costs a shift of
`τ log A` in the exponential moment. -/
theorem countA_exponential_moment_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    {A τ : ℝ} (hA : 1 ≤ A) (hτ : 0 < τ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (A * Real.exp (-t / τ)))
    {q : ℝ} (hq : 0 ≤ q) (hqτ : q ≤ (2 * τ)⁻¹) :
    Integrable (fun ω ↦ Real.exp (q * (X ω).toReal)) μ ∧
      ∫ ω, Real.exp (q * (X ω).toReal) ∂μ ≤
        Real.exp (q * (τ * Real.log A)) * (1 + 2 * q * τ) := by
  let t₀ := τ * Real.log A
  have ht₀ : 0 ≤ t₀ := mul_nonneg hτ.le (Real.log_nonneg hA)
  let Y : Ω → ℝ≥0∞ := fun ω ↦ X ω - ENNReal.ofReal t₀
  have hY : Measurable Y := hX.sub_const _
  have hYtail (t : ℝ) (ht : 0 ≤ t) :
      μ {ω | ENNReal.ofReal t < Y ω} ≤ ENNReal.ofReal (1 * Real.exp (-t / τ)) := by
    have hset : {ω | ENNReal.ofReal t < Y ω} = {ω | ENNReal.ofReal (t + t₀) < X ω} := by
      ext ω
      simpa only [Set.mem_ofPred_eq, Y, ENNReal.ofReal_add ht ht₀] using
        (lt_tsub_iff_right : ENNReal.ofReal t < X ω - ENNReal.ofReal t₀ ↔
          ENNReal.ofReal t + ENNReal.ofReal t₀ < X ω)
    have hexp : A * Real.exp (-(t + t₀) / τ) = 1 * Real.exp (-t / τ) := by
      rw [show -(t + t₀) / τ = -(Real.log A) + (-t / τ) by
        dsimp only [t₀]
        field_simp
        ring, Real.exp_add, ← mul_assoc, Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hA),
        mul_inv_cancel₀ (zero_lt_one.trans_le hA).ne']
    rw [hset, ← hexp]
    exact htail _ (add_nonneg ht ht₀)
  obtain ⟨hYfin, hmoment⟩ :=
    pre_count_exponential_moment hY zero_le_one hτ hYtail
  obtain ⟨hYi, hYbound⟩ := hmoment q hq hqτ
  have hle : ∀ᵐ ω ∂μ, Real.exp (q * (X ω).toReal) ≤
      Real.exp (q * t₀) * Real.exp (q * (Y ω).toReal) := by
    filter_upwards [hYfin] with ω hω
    have hXfin : X ω ≠ ∞ := by
      intro htop
      exact hω (by simp [Y, htop])
    have hYeq : (Y ω).toReal = max ((X ω).toReal - t₀) 0 := by
      dsimp only [Y]
      rw [← ENNReal.ofReal_toReal hXfin, ← ENNReal.ofReal_sub _ ht₀, ENNReal.toReal_ofReal',
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    have hle : (X ω).toReal ≤ t₀ + (Y ω).toReal := by
      rw [hYeq]
      linarith only [le_max_left ((X ω).toReal - t₀) 0]
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hq)
  have hmajor := hYi.const_mul (Real.exp (q * t₀))
  have hi : Integrable (fun ω ↦ Real.exp (q * (X ω).toReal)) μ :=
    hmajor.mono' (hX.ennreal_toReal.const_mul q |>.exp |>.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hle)
  refine ⟨hi, (integral_mono_ae hi hmajor hle).trans ?_⟩
  rw [integral_const_mul]
  rw [mul_one] at hYbound
  exact mul_le_mul_of_nonneg_left hYbound (Real.exp_nonneg _)

end AnomalousScaling.Root
