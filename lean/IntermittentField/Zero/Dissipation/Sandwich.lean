module

public import IntermittentField.Corollaries.DissPair.Sandwich
import IntermittentField.Zero.Comparison.Scale
import AnomalousScaling.Model.CellPartition.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # The pair measure of `A(P)` between the sums over `A^-(P)` and `A^+(P)` (09:10)

For a finite measure `ρ` which charges no face of the children `Q_a` of `P = x + □_n` (`ρ(∂Q_a) = 0`),
`(ρ ⊗ ρ)(A(P))` lies between `∑_{A^-} ρ(Q_a) ρ(Q_{a'})` and `∑_{A^+} ρ(Q_a) ρ(Q_{a'})`
(`zdiss_sandwich_measure`); this is `dpair_sandwich` for a measure `ρ` in place of `f dx`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The children of `P` cover `P` up to their faces: `P ∖ ⋃ Q_a ⊆ ⋃ ∂Q_a`. -/
theorem zdiss_sdiff_subset_frontier (x : Vec d) {n n' : ℤ} (hn : n' ≤ n) :
    cube x n \ ⋃ a ∈ dpairIdx d n n', dpairQ x n' a ⊆ ⋃ a ∈ dpairIdx d n n', frontier (dpairQ x n' a) := by
  intro z hz
  obtain ⟨hzP, hzU⟩ := hz
  have hnull : volume (cube x n \ ⋃ a ∈ dpairIdx d n n', dpairQ x n' a) = 0 := by
    have := (ae_eq_set.1 (cube_cellPartition hn x).2.2).1
    convert this using 3
    ext w; simp [dpairIdx, dpairQ, latticePt]
  have hopen : IsOpen (cube x n) := by
    rw [zcomp_cube_eq_ball]; exact Metric.isOpen_ball
  have hcl : z ∈ closure (⋃ a ∈ dpairIdx d n n', dpairQ x n' a) := by
    rw [mem_closure_iff]
    intro O hO hzO
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : O ∩ cube x n ⊆ cube x n \ ⋃ a ∈ dpairIdx d n n', dpairQ x n' a := fun w hw ↦
      ⟨hw.2, fun hw' ↦ by
        have : w ∈ O ∩ ⋃ a ∈ dpairIdx d n n', dpairQ x n' a := ⟨hw.1, hw'⟩
        rwa [hempty] at this⟩
    have := (hO.inter hopen).measure_pos volume ⟨z, hzO, hzP⟩
    exact this.ne' (measure_mono_null hsub hnull)
  rw [show (⋃ a ∈ dpairIdx d n n', dpairQ x n' a) =
      ⋃ a ∈ (↑(dpairIdx d n n') : Set (Fin d → ℤ)), dpairQ x n' a by simp only [Finset.mem_coe],
    (dpairIdx d n n').finite_toSet.closure_biUnion] at hcl
  simp only [Set.mem_iUnion, Finset.mem_coe] at hcl ⊢
  obtain ⟨a, ha, hza⟩ := hcl
  refine ⟨a, ha, ?_⟩
  have hQ : IsOpen (dpairQ x n' a) := by
    rw [dpairQ, zcomp_cube_eq_ball]; exact Metric.isOpen_ball
  rw [frontier, hQ.interior_eq]
  exact ⟨hza, fun h ↦ hzU (Set.mem_iUnion₂.2 ⟨a, ha, h⟩)⟩

/-- **The box sandwich for a measure** (09:10). -/
theorem zdiss_sandwich_measure (x : Vec d) {n n' : ℤ} (hn : n' ≤ n) (ρ : Measure (Vec d))
    [IsFiniteMeasure ρ] (hfr : ∀ a ∈ dpairIdx d n n', ρ (frontier (dpairQ x n' a)) = 0) :
    ∑ p ∈ dpairLow d n n', ρ (dpairQ x n' p.1) * ρ (dpairQ x n' p.2) ≤ (ρ.prod ρ) (dpairA x n) ∧
      (ρ.prod ρ) (dpairA x n) ≤ ∑ p ∈ dpairHigh d n n', ρ (dpairQ x n' p.1) * ρ (dpairQ x n' p.2) := by
  classical
  have hmeas : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
      MeasurableSet (dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) := fun p ↦
    (measurableSet_dpairQ _ _ _).prod (measurableSet_dpairQ _ _ _)
  have hunion : ∀ S : Finset ((Fin d → ℤ) × (Fin d → ℤ)), S ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' →
      (ρ.prod ρ) (⋃ p ∈ S, dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) =
        ∑ p ∈ S, ρ (dpairQ x n' p.1) * ρ (dpairQ x n' p.2) := by
    intro S hS
    rw [measure_biUnion_finset ((dpair_boxes_disjoint x hn).subset (by exact_mod_cast hS))
      (fun p _ ↦ hmeas p)]
    exact Finset.sum_congr rfl fun p _ ↦ Measure.prod_prod _ _
  have hLow : dpairLow d n n' ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' := Finset.filter_subset _ _
  have hHigh : dpairHigh d n n' ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' := Finset.filter_subset _ _
  constructor
  · rw [← hunion _ hLow]
    refine measure_mono fun z hz ↦ ?_
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact dpair_box_subset_A hn hp hz
  · rw [← hunion _ hHigh]
    set U := ⋃ a ∈ dpairIdx d n n', dpairQ x n' a with hU
    have hnull : ρ (cube x n \ U) = 0 :=
      measure_mono_null (zdiss_sdiff_subset_frontier x hn)
        (measure_biUnion_null_iff (dpairIdx d n n').countable_toSet |>.2 hfr)
    have hN : (ρ.prod ρ) ((cube x n ×ˢ cube x n) \ ⋃ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n',
        dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) = 0 := by
      have hU' : ⋃ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n', dpairQ x n' p.1 ×ˢ dpairQ x n' p.2 =
          U ×ˢ U := by
        ext z; simp only [hU, Set.mem_iUnion, Finset.mem_product, Set.mem_prod, exists_prop]
        constructor
        · rintro ⟨p, ⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨p.1, h1, h3⟩, p.2, h2, h4⟩
        · rintro ⟨⟨a, h1, h3⟩, a', h2, h4⟩; exact ⟨(a, a'), ⟨h1, h2⟩, h3, h4⟩
      rw [hU']
      refine measure_mono_null (t := ((cube x n \ U) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (cube x n \ U)))
        ?_ (measure_union_null ?_ ?_)
      · rintro ⟨u, u'⟩ ⟨⟨h1, h2⟩, h3⟩
        by_cases hu : u ∈ U
        · exact Or.inr ⟨trivial, h2, fun hu' ↦ h3 ⟨hu, hu'⟩⟩
        · exact Or.inl ⟨⟨h1, hu⟩, trivial⟩
      · rw [Measure.prod_prod, hnull, zero_mul]
      · rw [Measure.prod_prod, hnull, mul_zero]
    have hAsub : dpairA x n ⊆ (⋃ p ∈ dpairHigh d n n', dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) ∪
        ((cube x n ×ˢ cube x n) \ ⋃ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n',
          dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) := by
      intro z hzA
      by_cases hz : z ∈ ⋃ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n', dpairQ x n' p.1 ×ˢ dpairQ x n' p.2
      · left
        simp only [Set.mem_iUnion, exists_prop] at hz ⊢
        obtain ⟨p, hp, hzp⟩ := hz
        exact ⟨p, dpair_mem_high hp hzp hzA, hzp⟩
      · right
        exact ⟨⟨hzA.1, hzA.2.1⟩, hz⟩
    calc (ρ.prod ρ) (dpairA x n) ≤ (ρ.prod ρ) ((⋃ p ∈ dpairHigh d n n',
          dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) ∪ ((cube x n ×ˢ cube x n) \ ⋃ p ∈ dpairIdx d n n' ×ˢ
            dpairIdx d n n', dpairQ x n' p.1 ×ˢ dpairQ x n' p.2)) := measure_mono hAsub
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hN, add_zero])

end IntermittentField
