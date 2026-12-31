module

public import AnomalousScaling.Root.CountA.ExcessMoment
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-!
# A uniform small exponential moment for an excess tail

The two count tails in `sections/07-root.tex:409–419` are integrated
with their respective shifts.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

/-- An exponential tail with prefactor `A` gives a small moment when both
the order times the tail scale and the order times the shift are small. -/
theorem countA_lintegral_exp_excess_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    {A τ m : ℝ} (hA : 1 ≤ A) (hτ : 0 < τ) (hm : 0 ≤ m)
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (A * Real.exp (-t / τ)))
    (hmτ : m * τ ≤ 1 / 40) (hshift : m * (τ * Real.log A) ≤ 1 / 20) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (m * (X ω).toReal)) ∂μ ≤ ENNReal.ofReal (5 / 4) := by
  have hmτ' : m ≤ (2 * τ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith only [hmτ]
  obtain ⟨hI, hM⟩ := countA_exponential_moment_shift hX hA hτ htail hm hmτ'
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine hM.trans ((mul_le_mul (Real.exp_le_exp.2 hshift)
    (show 1 + 2 * m * τ ≤ 21 / 20 by linarith only [hmτ])
    (by positivity) (Real.exp_nonneg _)).trans ?_)
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
  have he' : Real.exp (1 / 20) ≤ 20 / 19 := he.trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_right he' (by norm_num)).trans (by norm_num)

end AnomalousScaling.Root
