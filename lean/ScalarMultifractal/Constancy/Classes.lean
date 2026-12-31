module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Classes of measures determined by null sets (Section 10.3)

Source: `sections/10-typical.tex:93`. The events of the zero-one law of Theorem 3.16 have the
form `μ|_V ∈ 𝓘`, where the class `𝓘` of finite measures contains `0`, is stable under sums, and is
closed under approximation up to small mass. The two kinds of examples are the measures which do not
charge the sets of a family, and those carried by a set of a family stable under countable unions. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ScalarMultifractal.Constancy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A class of finite measures determined by the null sets and closed under approximation. -/
structure IsNullClass (I : Measure X → Prop) : Prop where
  zero : I 0
  add : ∀ ρ₁ ρ₂ : Measure X, I ρ₁ → I ρ₂ → I (ρ₁ + ρ₂)
  lim : ∀ ρ : Measure X, IsFiniteMeasure ρ → (∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ' : Measure X, IsFiniteMeasure ρ' ∧
    I ρ' ∧ ∀ E, MeasurableSet E → ρ' E = 0 → ρ E ≤ ε) → I ρ

/-- A null class is stable under absolute continuity. -/
theorem IsNullClass.of_ac {I : Measure X → Prop} (hI : IsNullClass I) {ρ ρ' : Measure X}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] (h : ρ ≪ ρ') (h' : I ρ') : I ρ :=
  hI.lim ρ inferInstance fun _ _ ↦ ⟨ρ', inferInstance, h', fun _ _ hE ↦ (h hE).trans_le zero_le⟩

/-- Reading the image and then the restriction to a set preserves null classes. -/
theorem IsNullClass.map_restrict {I : Measure Y → Prop} (hI : IsNullClass I) {f : X → Y}
    (hf : Measurable f) {V : Set Y} (hV : MeasurableSet V) :
    IsNullClass fun ρ : Measure X ↦ I ((ρ.map f).restrict V) where
  zero := by simpa using hI.zero
  add ρ₁ ρ₂ h₁ h₂ := by
    rw [Measure.map_add _ _ hf, Measure.restrict_add]
    exact hI.add _ _ h₁ h₂
  lim ρ _ h := hI.lim _ inferInstance fun ε hε ↦ by
    obtain ⟨ρ', _, h₁, h₂⟩ := h ε hε
    refine ⟨_, inferInstance, h₁, fun E hE h0 ↦ ?_⟩
    rw [Measure.restrict_apply hE, Measure.map_apply hf (hE.inter hV)] at h0 ⊢
    exact h₂ _ (hf (hE.inter hV)) h0

/-- The measures which do not charge the sets of a family. -/
theorem isNullClass_null (S : Set (Set X)) :
    IsNullClass fun ρ : Measure X ↦ ∀ E ∈ S, MeasurableSet E → ρ E = 0 where
  zero := by simp
  add ρ₁ ρ₂ h₁ h₂ E hE hm := by simp [h₁ E hE hm, h₂ E hE hm]
  lim ρ _ h E hE hm := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨ρ', _, h₁, h₂⟩ := h ε hε
    simpa using h₂ E hm (h₁ E hE hm)) bot_le

/-- The measures carried by a set of a family which is stable under countable unions. -/
theorem isNullClass_full {S : Set (Set X)} (h0 : ∅ ∈ S) (hS : ∀ E : ℕ → Set X, (∀ n, E n ∈ S) → ⋃ n, E n ∈ S) :
    IsNullClass fun ρ : Measure X ↦ ∃ E ∈ S, MeasurableSet E ∧ ρ Eᶜ = 0 where
  zero := ⟨∅, h0, .empty, rfl⟩
  add := by
    rintro ρ₁ ρ₂ ⟨E, hE, hEm, h₁⟩ ⟨F, hF, hFm, h₂⟩
    refine ⟨⋃ n : ℕ, if n = 0 then E else F, hS _ fun n ↦ ?_, .iUnion fun n ↦ ?_, ?_⟩
    · split <;> assumption
    · split <;> assumption
    · rw [Measure.add_apply, measure_mono_null (compl_subset_compl.2 ?_) h₁,
        measure_mono_null (compl_subset_compl.2 ?_) h₂, add_zero]
      · exact fun x hx ↦ mem_iUnion.2 ⟨1, hx⟩
      · exact fun x hx ↦ mem_iUnion.2 ⟨0, hx⟩
  lim ρ _ h := by
    have (n : ℕ) : ∃ E ∈ S, MeasurableSet E ∧ ρ Eᶜ ≤ (n : ℝ≥0∞)⁻¹ := by
      obtain ⟨ρ', _, ⟨E, hE, hm, h₁⟩, h₂⟩ := h (n : ℝ≥0∞)⁻¹ (by simp)
      exact ⟨E, hE, hm, h₂ _ hm.compl h₁⟩
    choose E hE hm hle using this
    refine ⟨⋃ n, E n, hS E hE, .iUnion hm, le_antisymm ?_ bot_le⟩
    exact ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦
      (measure_mono (compl_subset_compl.2 (subset_iUnion E n))).trans (hle n)

end ScalarMultifractal.Constancy
