module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The law of the uniform cell and the shells (`sections/09-path.tex`, Section 9)

Section 9 integrates over the shells and a uniformly distributed cell `Q ∈ 𝒞_n(□_k)`: the product
of `uniformOn (cellIndex d n k)` with the law of the shells. Integrals and probabilities for this
product are bounded cell by cell. -/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The integral for the uniform cell and an independent sample is the average over the cells. -/
theorem ljupA_lintegral_cellLaw (n k : ℤ) (P : Measure Ω) [SFinite P]
    (F : (Fin d → ℤ) × Ω → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q ∂((uniformOn (cellIndex d n k)).prod P) =
      (Nat.card (cellIndex d n k) : ℝ≥0∞)⁻¹ *
        ∑ z ∈ (finite_cellIndex d n k).toFinset, ∫⁻ ω, F (z, ω) ∂P := by
  have hfin := finite_cellIndex d n k
  rw [lintegral_prod F hF.aemeasurable, uniformOn, ProbabilityTheory.cond, lintegral_smul_measure,
    smul_eq_mul,
    Measure.count_apply_finite _ hfin, Nat.card_eq_card_finite_toFinset hfin]
  congr 1
  conv_lhs => rw [← hfin.coe_toFinset]
  rw [lintegral_finset]
  simp

/-- A bound uniform in the cell passes to the integral over the uniform cell. -/
theorem ljupA_lintegral_cellLaw_le (n k : ℤ) (P : Measure Ω) [SFinite P]
    (F : (Fin d → ℤ) × Ω → ℝ≥0∞) (hF : Measurable F) {s : ℝ≥0∞}
    (h : ∀ z ∈ cellIndex d n k, ∫⁻ ω, F (z, ω) ∂P ≤ s) :
    ∫⁻ q, F q ∂((uniformOn (cellIndex d n k)).prod P) ≤ s := by
  have hfin := finite_cellIndex d n k
  rw [ljupA_lintegral_cellLaw n k P F hF, Nat.card_eq_card_finite_toFinset hfin]
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ s fun z hz ↦
    h z (hfin.mem_toFinset.1 hz)) _).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left zero_le (ENNReal.inv_mul_le_one _)

/-- If every cell's section of the event `B` has probability at most `s`, then `B` has probability
at most `s` for the uniform cell and the sample (`B` need not be measurable). -/
theorem ljupA_cellLaw_le (n k : ℤ) (P : Measure Ω) [SFinite P] (B : Set ((Fin d → ℤ) × Ω))
    {s : ℝ≥0∞} (h : ∀ z ∈ cellIndex d n k, P {ω | (z, ω) ∈ B} ≤ s) :
    (uniformOn (cellIndex d n k)).prod P B ≤ s := by
  set B' : Set ((Fin d → ℤ) × Ω) := {q | q.2 ∈ toMeasurable P {ω | (q.1, ω) ∈ B}} with hB'
  have hm : MeasurableSet B' := by
    refine measurableSet_setOfPred.2 (measurable_from_prod_countable_right fun z ↦ ?_)
    exact measurableSet_setOfPred.1 (measurableSet_toMeasurable P {ω | (z, ω) ∈ B})
  have hsub : B ⊆ B' := fun q hq ↦ subset_toMeasurable P {ω | (q.1, ω) ∈ B} hq
  refine (measure_mono hsub).trans ?_
  rw [← lintegral_indicator_one hm]
  refine ljupA_lintegral_cellLaw_le n k P _ (measurable_one.indicator hm) fun z hz ↦ ?_
  have : ∫⁻ ω, B'.indicator 1 (z, ω) ∂P = P (toMeasurable P {ω | (z, ω) ∈ B}) := by
    rw [← lintegral_indicator_one (measurableSet_toMeasurable _ _)]
    rfl
  rw [this, measure_toMeasurable]
  exact h z hz

end LagrangianIntermittency
