module

public import QuenchedIntermittency.Common.LLL.Finite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Measure.Real

/-! # The relative local lemma

Section 11, Step 6c, (e.ord6.lll) (`12-order.tex:307–311`): for disjoint finite sets `H`, `J` of vertices,
`P[⋂_{H ∪ J} E_uᶜ] ≥ ∏_J (1 - x_u) P[⋂_H E_uᶜ]`. The vertices may form an infinite set, and by continuity from
above `H` may be any countable set.
-/

public section

open MeasureTheory ProbabilityTheory

namespace QuenchedIntermittency.OrderTiltEvent

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **The relative local lemma**, (e.ord6.lll). -/
theorem lll_relative [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (Γ : ι → Finset ι)
    (hind : ∀ i, ∀ S : Finset ι, (∀ j ∈ S, j ≠ i ∧ j ∉ Γ i) →
      P (A i ∩ Common.lllB A S) = P (A i) * P (Common.lllB A S))
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hP : ∀ i, P.real (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) {H J : Finset ι} (hHJ : Disjoint H J) :
    (∏ j ∈ J, (1 - x j)) * P.real (⋂ i ∈ H, (A i)ᶜ) ≤ P.real (⋂ i ∈ H ∪ J, (A i)ᶜ) := by
  have h0 (j : ι) : 0 ≤ 1 - x j := sub_nonneg.2 (hx j).2.le
  -- the conditional bound, without division
  have key (S : Finset ι) : ∀ i ∉ S, P.real (A i ∩ Common.lllB A S) ≤ x i * P.real (Common.lllB A S) := by
    induction S using Finset.strongInduction with
    | H S ih =>
    intro i hi
    let near := S.filter (· ∈ Γ i)
    let far := S.filter (· ∉ Γ i)
    have hunion : near ∪ far = S := Finset.filter_union_filter_not_eq _ _
    have hchain := Common.lll_chain hA hx far near (Finset.disjoint_filter_filter_not _ _ _)
      (hunion.symm ▸ ih)
    rw [hunion] at hchain
    have hprod : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ near, (1 - x j) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (fun j hj ↦ (Finset.mem_filter.1 hj).2)
        (fun j _ ↦ h0 j) fun j _ _ ↦ sub_le_self _ (hx j).1
    have hfar : P.real (A i ∩ Common.lllB A far) = P.real (A i) * P.real (Common.lllB A far) := by
      simp only [Measure.real, ← ENNReal.toReal_mul]
      refine congrArg _ (hind i far fun j hj ↦ ?_)
      obtain ⟨hjS, hj⟩ := Finset.mem_filter.1 hj
      exact ⟨fun h ↦ hi (h ▸ hjS), hj⟩
    calc P.real (A i ∩ Common.lllB A S)
        ≤ P.real (A i ∩ Common.lllB A far) := measureReal_mono
          (Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left (Finset.filter_subset _ _)))
      _ ≤ x i * (∏ j ∈ near, (1 - x j)) * P.real (Common.lllB A far) := by
          rw [hfar]
          exact mul_le_mul_of_nonneg_right
            ((hP i).trans (mul_le_mul_of_nonneg_left hprod (hx i).1)) measureReal_nonneg
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hchain (hx i).1
  rw [Finset.union_comm]
  exact Common.lll_chain hA hx H J hHJ.symm fun U _ ↦ key U

/-- If every finite intersection of a countable family has measure at least `p`, so has the whole
intersection. -/
theorem le_measure_iInter_of_finset [Countable ι] (P : Measure Ω) [IsFiniteMeasure P] {B : ι → Set Ω}
    (hB : ∀ i, MeasurableSet (B i)) {p : ENNReal} (h : ∀ S : Finset ι, p ≤ P (⋂ i ∈ S, B i)) :
    p ≤ P (⋂ i, B i) := by
  have hdir : Directed (· ⊇ ·) fun S : Finset ι ↦ ⋂ i ∈ S, B i := by
    classical
    exact fun S T ↦ ⟨S ∪ T, Set.biInter_subset_biInter_left Finset.subset_union_left,
      Set.biInter_subset_biInter_left Finset.subset_union_right⟩
  have heq : (⋂ i, B i) = ⋂ S : Finset ι, ⋂ i ∈ S, B i := Set.iInter_eq_iInter_finset B
  rw [heq, hdir.measure_iInter (fun S ↦ (S.measurableSet_biInter fun i _ ↦ hB i).nullMeasurableSet)
    ⟨∅, measure_ne_top _ _⟩]
  exact le_iInf h

/-- **The relative local lemma for a countable set of vertices**: adding the finite set `J` to the
vertices `V` costs the factor `∏_J (1 - x_u)`. -/
theorem lll_relative_countable [Countable ι] [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (Γ : ι → Finset ι)
    (hind : ∀ i, ∀ S : Finset ι, (∀ j ∈ S, j ≠ i ∧ j ∉ Γ i) →
      P (A i ∩ Common.lllB A S) = P (A i) * P (Common.lllB A S))
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hP : ∀ i, P.real (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) (V : Set ι) (J : Finset ι) :
    ENNReal.ofReal (∏ j ∈ J, (1 - x j)) * P (⋂ i ∈ V \ J, (A i)ᶜ) ≤ P (⋂ i ∈ V, (A i)ᶜ) := by
  have h0 : 0 ≤ ∏ j ∈ J, (1 - x j) := Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hx j).2.le
  rw [Set.biInter_eq_iInter V fun i _ ↦ (A i)ᶜ]
  refine le_measure_iInter_of_finset P (B := fun i : V ↦ (A i)ᶜ) (fun i ↦ (hA i).compl) fun S ↦ ?_
  let H := S.map (Function.Embedding.subtype (· ∈ V)) \ J
  have h := lll_relative P hA Γ hind hx hP (H := H) (J := J) Finset.sdiff_disjoint
  have h1 : P (⋂ i ∈ V \ J, (A i)ᶜ) ≤ P (⋂ i ∈ H, (A i)ᶜ) := by
    refine measure_mono (Set.biInter_subset_biInter_left fun i hi ↦ ?_)
    obtain ⟨hi, hJ⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact ⟨j.2, hJ⟩
  have h2 : P (⋂ i ∈ H ∪ J, (A i)ᶜ) ≤ P (⋂ i ∈ S, (A i.1)ᶜ) := by
    refine measure_mono fun ω hω ↦ Set.mem_iInter₂.2 fun i hi ↦ Set.mem_iInter₂.1 hω i.1 ?_
    rw [Finset.sdiff_union_self_eq_union]
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hi)
  refine (mul_le_mul_right h1 _).trans (le_trans ?_ h2)
  have h3 := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul h0, ofReal_measureReal, ofReal_measureReal] at h3

end QuenchedIntermittency.OrderTiltEvent
