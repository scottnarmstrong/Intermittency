module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Reindexing the uniform cell integral

The block-pair and grandchild partitions in AZ
`sections/11-second-order.tex:123-127` enumerate the same cells.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- An equivalence preserves the integral against normalized counting measure. -/
theorem so_lintegral_uniform_equiv {ι κ : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (e : ι ≃ κ) (f : κ → ℝ≥0∞) :
    (∫⁻ i, f (e i) ∂(Nat.card ι : ℝ≥0∞)⁻¹ • Measure.count) =
      ∫⁻ j, f j ∂(Nat.card κ : ℝ≥0∞)⁻¹ • Measure.count := by
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    lintegral_count, lintegral_count, Nat.card_congr e, e.tsum_eq f]

end AnomalousScaling.SecondOrder
