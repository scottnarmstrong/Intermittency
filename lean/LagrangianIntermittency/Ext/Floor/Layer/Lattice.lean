module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fintype.Basic

/-! # Nearest-neighbour walks in the lattice

The graph of face-neighbour sites used in Steps 1–3 of Lemma 9.3 of
`sections/06-floor.tex`. Coordinate interval products are connected in this graph. -/

public section

namespace LagrangianIntermittency.FloorLayer

open SimpleGraph

variable {d : ℕ}

/-- The nearest-neighbour graph underlying `IsFloorCrossing`. -/
@[expose] def floorGrid (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj u v := ∑ i, (u i - v i).natAbs = 1
  symm := ⟨by
    intro u v huv
    rw [← huv]
    apply Finset.sum_congr rfl
    intro i _
    omega⟩
  loopless := ⟨by simp⟩

/-- An edge changes one coordinate by one unit. -/
theorem floorGrid_adj_iff {u v : Fin d → ℤ} :
    (floorGrid d).Adj u v ↔ ∃ i, v = u + Pi.single i 1 ∨ v = u + Pi.single i (-1) := by
  classical
  change (∑ i, (u i - v i).natAbs = 1) ↔ _
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra! hEq
      simp [hEq] at h
    have hpos : 0 < (u i - v i).natAbs := by omega
    have hsingle (j : Fin d) : (u j - v j).natAbs ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun a ↦ (u a - v a).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hrest (j : Fin d) (hj : j ≠ i) : u j = v j := by
      have hsum := Finset.sum_erase_add (s := Finset.univ)
        (f := fun a ↦ (u a - v a).natAbs) (Finset.mem_univ i)
      have hle := Finset.single_le_sum (f := fun a ↦ (u a - v a).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      omega
    have hone := hsingle i
    rcases (show v i = u i + 1 ∨ v i = u i + (-1) by omega) with heq | heq
    · exact ⟨i, Or.inl (by ext j; by_cases hj : j = i <;> simp [hj, heq, hrest])⟩
    · exact ⟨i, Or.inr (by ext j; by_cases hj : j = i <;> simp [hj, heq, hrest])⟩
  · rintro ⟨i, rfl | rfl⟩
    all_goals
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp

private theorem update_reachable (S : Set (Fin d → ℤ)) (u : Fin d → ℤ) (i : Fin d)
    {a : ℤ} {n : ℕ} (h : ∀ t : ℤ, a ≤ t → t ≤ a + n → Function.update u i t ∈ S) :
    ((floorGrid d).induce S).Reachable
      ⟨Function.update u i a, h a le_rfl (by omega)⟩
      ⟨Function.update u i (a + n), h (a + n) (by omega) le_rfl⟩ := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    refine (ih (fun t ht ht' ↦ h t ht (by omega))).trans (Adj.reachable ?_)
    change (floorGrid d).Adj (Function.update u i (a + n))
      (Function.update u i (a + (n + 1 : ℕ)))
    refine floorGrid_adj_iff.2 ⟨i, Or.inl ?_⟩
    ext j
    by_cases hj : j = i
    · subst j
      simp
      omega
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

private theorem update_reachable_interval (S : Set (Fin d → ℤ)) (u : Fin d → ℤ) (i : Fin d)
    {a b : ℤ} (hab : a ≤ b)
    (h : ∀ t : ℤ, a ≤ t → t ≤ b → Function.update u i t ∈ S) :
    ((floorGrid d).induce S).Reachable
      ⟨Function.update u i a, h a le_rfl hab⟩
      ⟨Function.update u i b, h b hab le_rfl⟩ := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  exact update_reachable S u i h

/-- A product of integer intervals is nearest-neighbour preconnected. -/
theorem floorGrid_preconnected_pi (S : Fin d → Set ℤ)
    (hS : ∀ i, (S i).OrdConnected) :
    ((floorGrid d).induce {u | ∀ i, u i ∈ S i}).Preconnected := by
  intro u v
  classical
  let mix (s : Finset (Fin d)) : {w : Fin d → ℤ // ∀ i, w i ∈ S i} :=
    ⟨fun i ↦ if i ∈ s then v.1 i else u.1 i, fun i ↦ by
      dsimp only
      split
      · exact v.2 i
      · exact u.2 i⟩
  have move (s : Finset (Fin d)) : ((floorGrid d).induce {w : Fin d → ℤ | ∀ i, w i ∈ S i}).Reachable u (mix s) := by
    induction s using Finset.induction_on with
    | empty =>
      have heq : mix ∅ = u := Subtype.ext (by funext i; simp [mix])
      rw [heq]
    | insert i s hi ih =>
      apply ih.trans
      let w := (mix s).1
      have hwhole (t : ℤ) (ht : t ∈ S i) :
          Function.update w i t ∈ {w : Fin d → ℤ | ∀ j, w j ∈ S j} := by
        intro j
        by_cases hj : j = i
        · simpa [hj] using ht
        · simpa only [Function.update_of_ne hj] using (mix s).2 j
      have hleft : Function.update w i (u.1 i) = w := by
        have hwi : w i = u.1 i := by simp [w, mix, hi]
        rw [← hwi, Function.update_eq_self]
      have hright : Function.update w i (v.1 i) = (mix (insert i s)).1 := by
        funext j
        by_cases hj : j = i
        · simp [hj, mix]
        · simp [w, mix, Finset.mem_insert, hj]
      have hreach : ∀ {a b : ℤ} (ha : a ∈ S i) (hb : b ∈ S i), a ≤ b →
          ((floorGrid d).induce {w : Fin d → ℤ | ∀ j, w j ∈ S j}).Reachable
            ⟨Function.update w i a, hwhole a ha⟩ ⟨Function.update w i b, hwhole b hb⟩ :=
        fun ha hb hab ↦ update_reachable_interval _ w i hab
          (fun t h₁ h₂ ↦ hwhole t ((hS i).out ha hb ⟨h₁, h₂⟩))
      have h := (le_total (u.1 i) (v.1 i)).elim (hreach (u.2 i) (v.2 i))
        (fun hvu ↦ (hreach (v.2 i) (u.2 i) hvu).symm)
      have hleft' : (⟨Function.update w i (u.1 i), hwhole _ (u.2 i)⟩ :
          {w : Fin d → ℤ // ∀ j, w j ∈ S j}) = mix s := Subtype.ext hleft
      have hright' : (⟨Function.update w i (v.1 i), hwhole _ (v.2 i)⟩ :
          {w : Fin d → ℤ // ∀ j, w j ∈ S j}) = mix (insert i s) := Subtype.ext hright
      rwa [hleft', hright'] at h
  have heq : mix Finset.univ = v := Subtype.ext (by funext i; simp [mix])
  rw [← heq]
  exact move Finset.univ

/-- The nearest-neighbour lattice is preconnected. -/
theorem floorGrid_preconnected (d : ℕ) : (floorGrid d).Preconnected := by
  intro u v
  let S : Set (Fin d → ℤ) := {w | ∀ i, w i ∈ (Set.univ : Set ℤ)}
  have h := floorGrid_preconnected_pi (fun _ : Fin d ↦ (Set.univ : Set ℤ))
    (fun _ ↦ inferInstance) ⟨u, fun _ ↦ Set.mem_univ _⟩ ⟨v, fun _ ↦ Set.mem_univ _⟩
  exact h.map (Embedding.induce (G := floorGrid d) S).toHom

end LagrangianIntermittency.FloorLayer
