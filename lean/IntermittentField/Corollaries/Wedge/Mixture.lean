module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Cell averages as integrals against a mixture of laws

The expectation of a cell average `⨍_{y ∈ S} f (X_y)` of a bounded measurable `f` is the integral of `f` against
the finite measure `|S|⁻¹ ∑_{y ∈ S} law(X_y)` (Corollary 3.8: the law of `𝔹_Q` for a uniform cell `Q`). -/

public section

open MeasureTheory
open scoped NNReal

namespace IntermittentField.Corollaries.Wedge

variable {d : ℕ} {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

theorem exists_cellMixture {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set (Fin d → ℤ)} (hS : S.Finite)
    {X : (Fin d → ℤ) → Ω → Z} (hX : ∀ y ∈ S, AEMeasurable (X y) μ) :
    ∃ ν : Measure Z, IsFiniteMeasure ν ∧ ∀ f : Z → ℝ, Measurable f → (∃ C, ∀ z, |f z| ≤ C) →
      ∫ ω, AnomalousScaling.cellAvg S (fun y ↦ f (X y ω)) ∂μ = ∫ z, f z ∂ν := by
  have := hS.to_subtype
  let := Fintype.ofFinite S
  refine ⟨((Fintype.card S : ℝ≥0)⁻¹) • ∑ y : S, μ.map (X y), inferInstance, fun f hf ⟨C, hC⟩ ↦ ?_⟩
  have hi : ∀ y : S, Integrable (fun ω ↦ f (X y ω)) μ := fun y ↦ Integrable.of_bound
    (hf.comp_aemeasurable (hX y y.2)).aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
      simpa using hC _)
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure]
  · simp only [AnomalousScaling.cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    rw [integral_div, integral_finsetSum _ fun y _ ↦ hi y, div_eq_inv_mul, NNReal.smul_def]
    simp only [NNReal.coe_inv, NNReal.coe_natCast, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_map (hX y y.2) hf.aestronglyMeasurable]
  · exact fun y _ ↦ Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
      simpa using hC z)

end IntermittentField.Corollaries.Wedge
