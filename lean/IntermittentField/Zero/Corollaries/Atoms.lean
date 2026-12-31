module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Averages over countable index sets as product measures (09:6)

Measures `ν` on a countable discrete space `Q` charge almost every point (`zcor_ae_atom`); statements
fibrewise on the atoms of `ν` give a.e. statements on `ν.prod P` (`zcor_ae_prod`), a.e. measurability
(`zcor_aemeasurable_prod`), and, for a finitely supported `ν`, integrability (`zcor_integrable_prod`);
then the iterated integral `∫ ω, ∫ q, f q ω ∂ν ∂P` is the integral on `ν.prod P`.
-/

public section

open MeasureTheory

namespace IntermittentField

variable {Q Ω : Type*} [MeasurableSpace Q] [MeasurableSingletonClass Q] [Countable Q]
  [MeasurableSpace Ω]

omit [MeasurableSingletonClass Q] in
/-- A measure on a countable discrete space charges almost every point. -/
theorem zcor_ae_atom (ν : Measure Q) : ∀ᵐ q ∂ν, ν {q} ≠ 0 := by
  rw [ae_iff]
  have : {q | ¬ ν {q} ≠ 0} = ⋃ q ∈ {q | ν {q} = 0}, {q} := by ext q; simp
  rw [this]
  exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun q hq ↦ hq

omit [MeasurableSingletonClass Q] in
/-- Fibrewise a.e. statements on the atoms of `ν` are a.e. statements on `ν.prod P`. -/
theorem zcor_ae_prod {ν : Measure Q} [SFinite ν] {P : Measure Ω} [SFinite P] {R : Q → Ω → Prop}
    (h : ∀ q, ν {q} ≠ 0 → ∀ᵐ ω ∂P, R q ω) : ∀ᵐ p ∂ν.prod P, R p.1 p.2 := by
  rw [ae_iff]
  have hs : {p : Q × Ω | ¬ R p.1 p.2} ⊆ ({q | ν {q} ≠ 0}ᶜ ×ˢ Set.univ) ∪
      ⋃ q ∈ {q | ν {q} ≠ 0}, {q} ×ˢ {ω | ¬ R q ω} := fun p hp ↦ by
    by_cases hq : ν {p.1} ≠ 0
    · exact Or.inr (Set.mem_biUnion hq ⟨rfl, hp⟩)
    · exact Or.inl ⟨hq, trivial⟩
  refine measure_mono_null hs (measure_union_null ?_ ?_)
  · have h0 : ν {q | ν {q} ≠ 0}ᶜ = 0 := by simpa [Set.compl_ofPred] using ae_iff.1 (zcor_ae_atom ν)
    rw [Measure.prod_prod, h0, zero_mul]
  · exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun q hq ↦ by
      rw [Measure.prod_prod, ae_iff.1 (h q hq), mul_zero]

/-- A function a.e. measurable in the second variable on each atom of `ν` is a.e. measurable on
`ν.prod P`. -/
theorem zcor_aemeasurable_prod {ν : Measure Q} [SFinite ν] {P : Measure Ω} [SFinite P] {E : Type*}
    [MeasurableSpace E] [Zero E] {f : Q → Ω → E}
    (h : ∀ q, ν {q} ≠ 0 → AEMeasurable (f q) P) :
    AEMeasurable (fun p : Q × Ω ↦ f p.1 p.2) (ν.prod P) := by
  classical
  have : ∀ q, ∃ g : Ω → E, Measurable g ∧ (ν {q} ≠ 0 → f q =ᵐ[P] g) := fun q ↦ by
    by_cases hq : ν {q} ≠ 0
    · obtain ⟨g, hg, hfg⟩ := h q hq
      exact ⟨g, hg, fun _ ↦ hfg⟩
    · exact ⟨fun _ ↦ 0, measurable_const, fun h' ↦ absurd h' hq⟩
  choose g hg hfg using this
  exact ⟨fun p ↦ g p.1 p.2, measurable_from_prod_countable_right fun q ↦ hg q,
    zcor_ae_prod (R := fun q ω ↦ f q ω = g q ω) fun q hq ↦ hfg q hq⟩

/-- Integrability on `ν.prod P` for a finitely supported probability measure `ν`. -/
theorem zcor_integrable_prod {ν : Measure Q} [IsFiniteMeasure ν] (S : Finset Q) (hS : ν (↑S)ᶜ = 0)
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Q × Ω → ℝ} (hf : AEMeasurable f (ν.prod P))
    (hI : ∀ q, ν {q} ≠ 0 → Integrable (fun ω ↦ f (q, ω)) P) : Integrable f (ν.prod P) := by
  refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [zcor_ae_atom ν] with q hq using hI q hq
  · have h1 : IntegrableOn (fun q ↦ ∫ ω, ‖f (q, ω)‖ ∂P) (↑S : Set Q) ν := by
      rw [← Set.biUnion_of_singleton (↑S : Set Q)]
      exact (integrableOn_finite_biUnion S.finite_toSet).2 fun q _ ↦ integrableOn_singleton
    have h2 : ν.restrict (↑S : Set Q) = ν :=
      Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hS |>.mono fun q hq ↦ by
        simpa using hq)
    simpa [IntegrableOn, h2] using h1

omit [MeasurableSingletonClass Q] [Countable Q] in
/-- The iterated integral is the integral on the product. -/
theorem zcor_integral_prod {ν : Measure Q} [IsFiniteMeasure ν] {P : Measure Ω} [SFinite P]
    {f : Q × Ω → ℝ} (hf : Integrable f (ν.prod P)) :
    ∫ ω, ∫ q, f (q, ω) ∂ν ∂P = ∫ p, f p ∂ν.prod P :=
  (integral_prod_symm f hf).symm

end IntermittentField
