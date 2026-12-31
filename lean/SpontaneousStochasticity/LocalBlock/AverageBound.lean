module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Fourth norms of averaged nonnegative error contributions -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory
open scoped ENNReal

/-- A common fourth-norm bound survives arithmetic averaging and
restriction to a measurable event. -/
theorem localBlock_averageBound_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (f : ι → Ω → ℝ) (K : ℝ≥0∞)
    (hK : ∀ i ∈ S, eLpNorm (f i) 4 μ ≤ K) :
    eLpNorm (fun ω => (S.card : ℝ)⁻¹ * ∑ i ∈ S, f i ω) 4 μ ≤ K := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · have hh : (fun ω => (((∅ : Finset ι).card : ℝ)⁻¹) * ∑ i ∈ (∅ : Finset ι), f i ω) = 0 := by
      funext ω
      simp
    rw [hh, eLpNorm_zero]
    exact bot_le
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hf : (fun ω => (S.card : ℝ)⁻¹ * ∑ i ∈ S, f i ω) =
      ((S.card : ℝ)⁻¹) • (∑ i ∈ S, f i) := by
    funext ω
    rw [Pi.smul_apply, Finset.sum_apply]
    rfl
  have hh : eLpNorm (∑ i ∈ S, f i) 4 μ ≤ (S.card : ℝ≥0∞) * K :=
    (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hK)
  rw [hf, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_right hh _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hn.ne', ENNReal.ofReal_one, one_mul]

/-- Pull a nonnegative scalar outside the fourth norm after inserting
an upper event. -/
theorem localBlock_indicator_scaled_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (hE : MeasurableSet E) (f : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C) (K : ℝ≥0∞)
    (hK : eLpNorm f 4 μ ≤ K) :
    eLpNorm (E.indicator (fun ω => C * f ω)) 4 μ ≤ ENNReal.ofReal C * K := by
  refine (eLpNorm_indicator_le _ hE).trans ?_
  change eLpNorm (C • f) 4 μ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC]
  exact mul_le_mul_right hK _

end SpontaneousStochasticity.LocalBlock
