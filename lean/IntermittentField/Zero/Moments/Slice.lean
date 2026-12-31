module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import IntermittentField.Corollaries.Separated.Abstract

/-! # Integrability on a product with a finitely supported discrete factor (09:5–6)

If `ρ` is a finite measure on a countable discrete space charging only the finite set `S`, a function
of `(c, ω)` is integrable against `ρ ⊗ P` as soon as it is a.e. strongly measurable and all its
sections at the atoms of `ρ` are integrable (`zmom_integrable_prod`); conversely an integrable
function has integrable sections at the atoms (`zmom_integrable_slice`).  `zmom_atom_uniformOn`
describes the atoms of the uniform measure on a finite set. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IntermittentField

variable {α Ω E : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- **Sections to the product**: integrability against `ρ ⊗ P` from integrability of the sections
at the atoms of a finitely supported `ρ`. -/
theorem zmom_integrable_prod [Countable α] [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (ρ : Measure α) [IsFiniteMeasure ρ] (P : Measure Ω) [SFinite P] {S : Set α} (hS : S.Finite)
    (hρS : ∀ c, ρ {c} ≠ 0 → c ∈ S) {F : α × Ω → E} (hF : AEStronglyMeasurable F (ρ.prod P))
    (hsl : ∀ c, ρ {c} ≠ 0 → Integrable (fun ω ↦ F (c, ω)) P) : Integrable F (ρ.prod P) := by
  refine ⟨hF, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF.enorm, lintegral_countable']
  rw [tsum_eq_sum (s := hS.toFinset)]
  · refine ENNReal.sum_lt_top.2 fun c _ ↦ ?_
    by_cases hc : ρ {c} = 0
    · simp [hc]
    · exact ENNReal.mul_lt_top (hsl c hc).2 (measure_lt_top ρ _)
  · intro c hc
    have : ρ {c} = 0 := by
      by_contra h
      exact hc (hS.mem_toFinset.2 (hρS c h))
    simp [this]

/-- **Product to sections**: an integrable function on `ρ ⊗ P` has integrable sections at the atoms
of `ρ`. -/
theorem zmom_integrable_slice [NormedAddCommGroup E] (ρ : Measure α) [SFinite ρ] (P : Measure Ω)
    [SFinite P]
    {F : α × Ω → E} (hF : Integrable F (ρ.prod P)) {c : α} (hc : ρ {c} ≠ 0) :
    Integrable (fun ω ↦ F (c, ω)) P :=
  Corollaries.Separated.sep_ae_atom (A := fun c ↦ Integrable (fun ω ↦ F (c, ω)) P)
    hF.prod_right_ae hc

/-- The atoms of the uniform measure on a finite set are its points. -/
theorem zmom_atom_uniformOn {I : Set α} [MeasurableSingletonClass α] (hI : I.Finite) {y : α} :
    uniformOn I {y} ≠ 0 ↔ y ∈ I := by
  rw [Ne, uniformOn_eq_zero_iff hI]
  simp [Set.inter_singleton_eq_empty]

/-- A property holding at every atom of a measure on a countable discrete space holds a.e. -/
theorem zmom_ae_atom [Countable α] [MeasurableSingletonClass α] {ρ : Measure α} {A : α → Prop}
    (h : ∀ q, ρ {q} ≠ 0 → A q) : ∀ᵐ q ∂ρ, A q := by
  rw [ae_iff]
  rw [← Set.biUnion_of_singleton {q | ¬ A q}]
  exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun q hq ↦ by
    by_contra h'; exact hq (h q h')

end IntermittentField
