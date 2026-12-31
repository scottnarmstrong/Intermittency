module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The moment arithmetic for a sum `1 + X + g` (Lemma 7.2)

`∫ (1 + X + g)^q ≤ 2^{q-1} (2^{q-1} (1 + ∫ X^q) + ∫ g^q)` on a probability space.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IntermittentField

theorem ivcoarse_moment_arith {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {g : Ω → ℝ≥0∞} (hXm : Measurable X)
    (hgm : Measurable g) {R K : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hX : ∫⁻ ω, ENNReal.ofReal (X ω) ^ p ∂μ ≤ R)
    (hg : (∫⁻ ω, g ω ^ p ∂μ) ^ (1 / p) ≤ K) :
    ∫⁻ ω, (1 + ENNReal.ofReal (X ω) + g ω) ^ p ∂μ ≤
      2 ^ (p - 1) * (2 ^ (p - 1) * (1 + R) + K ^ p) := by
  have hXm' : Measurable fun ω ↦ ENNReal.ofReal (X ω) := ENNReal.measurable_ofReal.comp hXm
  have hp0 : 0 < p := by linarith
  have hgK : ∫⁻ ω, g ω ^ p ∂μ ≤ K ^ p := by
    calc ∫⁻ ω, g ω ^ p ∂μ = ((∫⁻ ω, g ω ^ p ∂μ) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ K ^ p := ENNReal.rpow_le_rpow hg hp0.le
  have hA : ∫⁻ ω, (1 + ENNReal.ofReal (X ω)) ^ p ∂μ ≤ 2 ^ (p - 1) * (1 + R) := by
    calc ∫⁻ ω, (1 + ENNReal.ofReal (X ω)) ^ p ∂μ
        ≤ ∫⁻ ω, 2 ^ (p - 1) * (1 + ENNReal.ofReal (X ω) ^ p) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          have := ENNReal.rpow_add_le_mul_rpow_add_rpow 1 (ENNReal.ofReal (X ω)) hp
          simpa using this
      _ = 2 ^ (p - 1) * (1 + ∫⁻ ω, ENNReal.ofReal (X ω) ^ p ∂μ) := by
          have hm : Measurable fun ω ↦ 1 + ENNReal.ofReal (X ω) ^ p :=
            measurable_const.add (hXm'.pow_const p)
          rw [lintegral_const_mul _ hm, lintegral_add_left measurable_const]
          simp
      _ ≤ _ := by gcongr
  calc ∫⁻ ω, (1 + ENNReal.ofReal (X ω) + g ω) ^ p ∂μ
      ≤ ∫⁻ ω, 2 ^ (p - 1) * ((1 + ENNReal.ofReal (X ω)) ^ p + g ω ^ p) ∂μ :=
        lintegral_mono fun ω ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = 2 ^ (p - 1) * (∫⁻ ω, (1 + ENNReal.ofReal (X ω)) ^ p ∂μ + ∫⁻ ω, g ω ^ p ∂μ) := by
        have hm1 : Measurable fun ω ↦ (1 + ENNReal.ofReal (X ω)) ^ p :=
          (measurable_const.add hXm').pow_const p
        have hm : Measurable fun ω ↦ (1 + ENNReal.ofReal (X ω)) ^ p + g ω ^ p :=
          hm1.add (hgm.pow_const p)
        rw [lintegral_const_mul _ hm, lintegral_add_left hm1]
    _ ≤ _ := by gcongr
end IntermittentField
