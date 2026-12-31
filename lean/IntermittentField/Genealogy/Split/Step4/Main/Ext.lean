module

public import IntermittentField.Genealogy.Split.Step4.Close

/-! # Inserting the ending marks (Step 4 of Lemma 9.2, `06:84`)

`gnsplitExt e` sends a tuple `x` of the continuing marks (`e : Fin k' → Fin k` injective) to the tuple of all marks
with `Id` at the ending marks (the marks outside the range of `e`). A law `π₀` on all marks which is `δ_Id` at
the ending marks is the image of its restriction to the continuing marks. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d k k' : ℕ}

open scoped Classical in
/-- The tuple of all marks, with `Id` at the ending marks (those outside the range of `e`). -/
@[expose] noncomputable def gnsplitExt (e : Fin k' → Fin k) (x : Fin k' → Mat d) : Fin k → Mat d :=
  fun i ↦ if h : ∃ a, e a = i then x h.choose else 1

theorem gnsplitExt_apply {e : Fin k' → Fin k} (he : Function.Injective e) (x : Fin k' → Mat d) (a : Fin k') :
    gnsplitExt e x (e a) = x a := by
  have h : ∃ b, e b = e a := ⟨a, rfl⟩
  simp only [gnsplitExt, h, dite_true]
  rw [he h.choose_spec]

theorem gnsplitExt_of_not {e : Fin k' → Fin k} (x : Fin k' → Mat d) {i : Fin k} (hi : i ∉ Set.range e) :
    gnsplitExt e x i = 1 := by
  have h : ¬ ∃ b, e b = i := fun ⟨b, hb⟩ ↦ hi ⟨b, hb⟩
  simp only [gnsplitExt, h, dite_false]

theorem continuous_gnsplitExt (e : Fin k' → Fin k) : Continuous (gnsplitExt (d := d) e) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : ∃ a, e a = i
  · simp only [gnsplitExt, h, dite_true]; exact continuous_apply _
  · simp only [gnsplitExt, h, dite_false]; exact continuous_const

theorem norm_le_gnsplitExt {e : Fin k' → Fin k} (he : Function.Injective e) (x : Fin k' → Mat d) :
    ‖x‖ ≤ ‖gnsplitExt e x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a ↦ by
    rw [← gnsplitExt_apply he x a]; exact norm_le_pi_norm _ _

/-- A law which is `δ_Id` at the ending marks is the image of its restriction to the continuing marks. -/
theorem gnsplit_map_ext {e : Fin k' → Fin k} (he : Function.Injective e) {π₀ : Measure (Fin k → Mat d)}
    (hend : ∀ i, i ∉ Set.range e → ∀ᵐ x ∂π₀, x i = 1) :
    (π₀.map fun x a ↦ x (e a)).map (gnsplitExt e) = π₀ := by
  rw [Measure.map_map (continuous_gnsplitExt e).measurable (by fun_prop)]
  conv_rhs => rw [← Measure.map_id (μ := π₀)]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (em (i ∈ Set.range e)).elim
    (fun hi ↦ Eventually.of_forall fun _ h ↦ absurd hi h) fun hi ↦ (hend i hi).mono fun x hx _ ↦ hx] with x hx
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hi
    exact gnsplitExt_apply he _ a
  · exact (gnsplitExt_of_not _ hi).trans (hx i hi).symm

end IntermittentField
