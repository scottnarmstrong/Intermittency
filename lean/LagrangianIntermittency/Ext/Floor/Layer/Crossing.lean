module

public import LagrangianIntermittency.Ext.Floor.Layer.Cost
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card

/-! # The crossing counted by a walk leaving the outer cube

Step 1 of Lemma 9.3 of `sections/06-floor.tex`. Erase loops, take the
prefix ending at the first exit from the outer set, then take the suffix
starting at the last visit to the inner set. -/

public section

namespace LagrangianIntermittency.FloorLayer

open SimpleGraph Set

variable {d : ℕ}

private theorem firstExit {α : Type*} {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (B : Set α) (hu : u ∈ B) (hv : v ∉ B) :
    ∃ w ∉ B, ∃ q : G.Walk u w,
      q.support <+: p.support ∧ ∀ t ∈ q.support.dropLast, t ∈ B := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v h p ih =>
    by_cases hw : w ∈ B
    · obtain ⟨z, hz, q, hpre, hq⟩ := ih hw hv
      refine ⟨z, hz, q.cons h, (List.prefix_cons_inj u).2 hpre, ?_⟩
      intro t ht
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil] at ht
      exact (List.mem_cons.1 ht).elim (fun h ↦ h ▸ hu) (hq t)
    · refine ⟨w, hw, h.toWalk, ?_, ?_⟩
      · rw [Adj.support_toWalk, Walk.support_cons, ← p.cons_tail_support]
        exact ⟨p.support.tail, rfl⟩
      · simpa only [Adj.support_toWalk, List.dropLast_cons_cons, List.dropLast_singleton,
          List.mem_singleton, forall_eq] using hu

/-- A nonempty proper set has a nonempty external vertex boundary. -/
theorem floorBoundary_nonempty {P : Set (Fin d → ℤ)} (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) :
    (floorBoundary P).Nonempty := by
  obtain ⟨u, hu⟩ := hP
  obtain ⟨v, hv⟩ := hPc
  obtain ⟨p⟩ := floorGrid_preconnected d u v
  obtain ⟨w, hw, q, _, hq⟩ := firstExit p P hu hv
  have hn : ¬ q.Nil := fun hn ↦ hw (hn.eq ▸ hu)
  exact ⟨w, hw, q.penultimate, hq _ (q.penultimate_mem_dropLast_support hn), q.adj_penultimate hn⟩

private theorem suffix_dropLast {α : Type*} {l₁ l₂ : List α} (h : l₁ <:+ l₂) (hne : l₁ ≠ []) :
    l₁.dropLast <:+ l₂.dropLast := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l, (List.dropLast_append_of_ne_nil hne).symm⟩

private theorem crossing_sublist {α : Type*} {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) {A B : Set α} (hAB : A ⊆ B) (hu : u ∈ A) (hv : v ∉ B) :
    ∃ (a b : α) (q : G.Walk a b), a ∈ A ∧ b ∉ B ∧ q.IsPath ∧
      (∀ w ∈ q.support.tail, w ∉ A) ∧ (∀ w ∈ q.support.dropLast, w ∈ B) ∧
      List.Sublist q.support p.support := by
  classical
  obtain ⟨b, hb, q, hq, hqB⟩ := firstExit p.bypass B (hAB hu) hv
  obtain ⟨a, ha, t, ht, htA⟩ := firstExit q.reverse Aᶜ (fun h ↦ hb (hAB h)) (by simpa using hu)
  have hsub : t.reverse.support <:+ q.support := by
    simpa only [Walk.support_reverse, List.reverse_reverse] using ht.reverse
  have hall := hsub.sublist.trans (hq.sublist.trans p.support_bypass_sublist_support)
  refine ⟨a, b, t.reverse, Classical.not_not.1 ha, hb,
    (Walk.isPath_def _).2 (((Walk.isPath_def _).1 p.bypass_isPath).sublist
      (hsub.sublist.trans hq.sublist)),
    ?_, ?_, hall⟩
  · intro w hw
    rw [Walk.support_reverse, List.tail_reverse, List.mem_reverse] at hw
    exact htA w hw
  · exact fun w hw ↦ hqB w ((suffix_dropLast hsub t.reverse.support_ne_nil).subset hw)

private theorem tested_mem_outer {K₀ K₁ : Set (Fin d → ℤ)} (hK : K₀ ⊆ K₁)
    {u v : Fin d → ℤ} (p : (floorGrid d).Walk u v)
    (hu : u ∈ K₀) (hv : v ∉ K₁) (hp : ∀ w ∈ p.support.dropLast, w ∈ K₁)
    {w : Fin d → ℤ} (hw : w ∈ p.support.tail) : w ∈ K₁ ∪ floorBoundary K₁ := by
  classical
  by_cases h : w = v
  · subst w
    have hn : ¬ p.Nil := fun hn ↦ hv (hn.eq ▸ hK hu)
    exact Or.inr ⟨hv, _, hp _ (p.penultimate_mem_dropLast_support hn), p.adj_penultimate hn⟩
  · apply Or.inl
    apply hp
    have hm : w ∈ p.support := List.tail_subset _ hw
    rw [← List.dropLast_append_getLast p.support_ne_nil, List.mem_append,
      List.mem_singleton, p.getLast_support] at hm
    exact hm.resolve_right h

private theorem ncard_good_eq_cost {K₀ K₁ good : Set (Fin d → ℤ)}
    {u v : Fin d → ℤ} (p : (floorGrid d).Walk u v) (hp : p.IsPath) (hK : K₀ ⊆ K₁)
    (hu : u ∈ K₀) (hv : v ∉ K₁) (h₀ : ∀ w ∈ p.support.tail, w ∉ K₀)
    (h₁ : ∀ w ∈ p.support.dropLast, w ∈ K₁) :
    {w | w ∈ p.support.tail ∧ w ∈ good}.ncard = floorWalkCost (floorCost K₀ K₁ good) p := by
  classical
  let l := p.support.tail
  let L := l.toFinset.filter (· ∈ good)
  have hL : (L : Set (Fin d → ℤ)) = {w | w ∈ p.support.tail ∧ w ∈ good} := by
    ext w
    simp [L, l]
  rw [← hL, Set.ncard_coe_finset]
  have hnodup : l.Nodup := ((Walk.isPath_def _).1 hp).tail
  rw [show L.card = l.countP (· ∈ good) from hnodup.card_eq_countP]
  change l.countP (fun w ↦ decide (w ∈ good)) = (l.map (floorCost K₀ K₁ good)).sum
  have hcharge : ∀ w ∈ l, floorCost K₀ K₁ good w = if w ∈ good then 1 else 0 := by
    intro w hw
    simp [floorCost, tested_mem_outer hK p hu hv h₁ hw, h₀ w hw]
  clear_value l
  clear hL L hnodup
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, decide_eq_true_eq,
      hcharge w (List.mem_cons_self ..), ih (fun t ht ↦ hcharge t (List.mem_cons_of_mem _ ht))]
    exact Nat.add_comm _ _

/-- Every walk from the inner set to the outside of the outer set costs
at least the lower bound on the number of good sites on simple crossings.
The two tail conditions record the tested sites and the first exit. -/
theorem floorCostDistance_crossing_lower {K₀ K₁ good : Set (Fin d → ℤ)}
    (hne : K₀.Nonempty) (hK : K₀ ⊆ K₁) {N : ℕ}
    (hcross : ∀ {u v : Fin d → ℤ} (p : (floorGrid d).Walk u v), u ∈ K₀ → v ∉ K₁ → p.IsPath →
      (∀ w ∈ p.support.tail, w ∉ K₀) → (∀ w ∈ p.support.dropLast, w ∈ K₁) →
      N ≤ {w | w ∈ p.support.tail ∧ w ∈ good}.ncard)
    {v : Fin d → ℤ} (hv : v ∉ K₁) :
    N ≤ floorCostDistance K₀ (floorCost K₀ K₁ good) v := by
  classical
  obtain ⟨u, hu, p, hp⟩ := floorCostDistance_attained K₀ hne (floorCost K₀ K₁ good) v
  obtain ⟨a, b, q, ha, hb, hq, hq₀, hq₁, hsub⟩ := crossing_sublist p hK hu hv
  have hcount := hcross q ha hb hq hq₀ hq₁
  rw [ncard_good_eq_cost q hq hK ha hb hq₀ hq₁] at hcount
  rw [← hp]
  exact hcount.trans ((hsub.tail.map _).sum_le_sum (fun _ _ ↦ Nat.zero_le _))

end LagrangianIntermittency.FloorLayer
