module

public import IntermittentField.Corollaries.DissPair.Geom
import AnomalousScaling.Model.Core.Facts

/-! # The integral over `A(P)` between the sums over `A^-(P)` and `A^+(P)` -/

public section

open MeasureTheory Homogenization
open AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

theorem dpair_setIntegral_box {f : Vec d → ℝ} {S S' : Set (Vec d)} :
    ∫ z in S ×ˢ S', f z.1 * f z.2 = (∫ u in S, f u) * ∫ u in S', f u := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]

/-- **The box sandwich**: for `f ≥ 0` integrable on `P`, `∫_{A(P)} f ⊗ f` lies between the sums of
`∫_{Q_a} f ∫_{Q_{a'}} f` over the boxes of `A^-(P)` and `A^+(P)`. -/
theorem dpair_sandwich (x : Vec d) {n n' : ℤ} (hn : n' ≤ n) {f : Vec d → ℝ} (hf0 : ∀ u, 0 ≤ f u)
    (hfi : IntegrableOn f (cube x n)) :
    ∑ p ∈ dpairLow d n n', (∫ u in dpairQ x n' p.1, f u) * ∫ u in dpairQ x n' p.2, f u ≤
        ∫ z in dpairA x n, f z.1 * f z.2 ∧
      ∫ z in dpairA x n, f z.1 * f z.2 ≤
        ∑ p ∈ dpairHigh d n n', (∫ u in dpairQ x n' p.1, f u) * ∫ u in dpairQ x n' p.2, f u := by
  classical
  have hFi : IntegrableOn (fun z : Vec d × Vec d ↦ f z.1 * f z.2) (cube x n ×ˢ cube x n) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hfi hfi
  have hF0 : ∀ z : Vec d × Vec d, 0 ≤ f z.1 * f z.2 := fun z ↦ mul_nonneg (hf0 _) (hf0 _)
  have hbox : ∀ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n',
      dpairQ x n' p.1 ×ˢ dpairQ x n' p.2 ⊆ cube x n ×ˢ cube x n := fun p hp ↦
    Set.prod_mono (dpairQ_subset hn (Finset.mem_product.1 hp).1)
      (dpairQ_subset hn (Finset.mem_product.1 hp).2)
  have hmeas : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
      MeasurableSet (dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) := fun p ↦
    (measurableSet_dpairQ _ _ _).prod (measurableSet_dpairQ _ _ _)
  have hunion : ∀ S : Finset ((Fin d → ℤ) × (Fin d → ℤ)), S ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' →
      ∫ z in ⋃ p ∈ S, dpairQ x n' p.1 ×ˢ dpairQ x n' p.2, f z.1 * f z.2 =
        ∑ p ∈ S, (∫ u in dpairQ x n' p.1, f u) * ∫ u in dpairQ x n' p.2, f u := by
    intro S hS
    rw [integral_biUnion_finset _ (fun p _ ↦ hmeas p)
      ((dpair_boxes_disjoint x hn).subset (by exact_mod_cast hS))
      (fun p hp ↦ hFi.mono_set (hbox p (hS hp)))]
    exact Finset.sum_congr rfl fun p _ ↦ dpair_setIntegral_box
  have hLow : dpairLow d n n' ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' := Finset.filter_subset _ _
  have hHigh : dpairHigh d n n' ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' := Finset.filter_subset _ _
  have hAsub : dpairA x n ⊆ cube x n ×ˢ cube x n := fun z hz ↦ ⟨hz.1, hz.2.1⟩
  constructor
  · rw [← hunion _ hLow]
    refine setIntegral_mono_set (hFi.mono_set hAsub) (Filter.Eventually.of_forall hF0) ?_
    exact Filter.Eventually.of_forall fun z hz ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨p, hp, hz⟩ := hz
      exact dpair_box_subset_A hn hp hz
  · rw [← hunion _ hHigh]
    refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall hF0) ?_
    · exact hFi.mono_set (Set.iUnion₂_subset fun p hp ↦ hbox p (hHigh hp))
    · refine ae_le_set.2 (measure_mono_null (t := (cube x n ×ˢ cube x n) \
        ⋃ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n', dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) ?_
        (dpair_boxes_cover x hn))
      intro z ⟨hzA, hz⟩
      refine ⟨hAsub hzA, fun hz' ↦ hz ?_⟩
      simp only [Set.mem_iUnion, exists_prop] at hz' ⊢
      obtain ⟨p, hp, hzp⟩ := hz'
      exact ⟨p, dpair_mem_high hp hzp hzA, hzp⟩

end

end IntermittentField
