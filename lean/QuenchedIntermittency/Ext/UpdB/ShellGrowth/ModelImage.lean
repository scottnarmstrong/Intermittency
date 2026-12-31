module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # Almost sure properties of an image law

A property of all values of a measurable map `f` holds almost surely for the image law, even if
the property is not known to be measurable: for a finer Polish topology `f` is continuous,
and the law is
carried by a countable union of compact sets, the images of which are compact. -/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace QuenchedIntermittency.ShellGrowth

private theorem ae_map_of_forall_continuous {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [T2Space β] [MeasurableSpace β]
    [BorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : Continuous f)
    {p : β → Prop} (h : ∀ a, p (f a)) : ∀ᵐ b ∂μ.map f, p b := by
  have hK (n : ℕ) : ∃ K : Set α, IsCompact K ∧ μ Kᶜ < ((n : ℝ≥0∞) + 1)⁻¹ := by
    obtain ⟨K, -, hK, hlt⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := μ)
      (measure_ne_top _ _) (ε := ((n : ℝ≥0∞) + 1)⁻¹) (by simp)
    exact ⟨K, hK, by rwa [Set.compl_eq_univ_sdiff]⟩
  choose K hK hμ using hK
  have hB : MeasurableSet (⋃ n, f '' K n) :=
    .iUnion fun n ↦ ((hK n).image hf).isClosed.measurableSet
  have h0 : ∀ᵐ b ∂μ.map f, b ∈ ⋃ n, f '' K n := by
    refine (ae_map_iff hf.aemeasurable hB).2 (measure_mono_null (t := ⋂ n, (K n)ᶜ) ?_ ?_)
    · refine fun a ha ↦ Set.mem_iInter.2 fun n hn ↦ ha ?_
      exact Set.mem_iUnion.2 ⟨n, a, hn, rfl⟩
    · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.2 hε).ne'
      rw [zero_add]
      refine (measure_mono (Set.iInter_subset _ n)).trans ((hμ n).le.trans (le_trans ?_ hn.le))
      exact ENNReal.inv_le_inv.2 le_self_add
  filter_upwards [h0] with b hb
  obtain ⟨n, a, -, rfl⟩ := Set.mem_iUnion.1 hb
  exact h a

/-- A property of all values of a measurable map on a standard Borel space holds almost surely for
the image of a finite measure. -/
theorem ae_map_of_forall {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [TopologicalSpace β] [T2Space β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : Measurable f) {p : β → Prop}
    (h : ∀ a, p (f a)) : ∀ᵐ b ∂μ.map f, p b := by
  let t := upgradeStandardBorel α
  obtain ⟨t', hle, hcont, hpol⟩ := hf.exists_continuous
  have hb : @BorelSpace α t' _ := @BorelSpace.mk α t' _
    ((@BorelSpace.measurable_eq α t.toTopologicalSpace _ _).trans
      (borel_eq_borel_of_le hpol t.toPolishSpace hle).symm)
  exact @ae_map_of_forall_continuous α β t' hpol _ hb _ _ _ _ μ _ f hcont p h

end QuenchedIntermittency.ShellGrowth
