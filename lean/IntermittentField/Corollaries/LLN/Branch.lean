module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The branch heights of the star (Corollary 3.12(a), `06:154`)

For the sampling tree with the root `0` as parent of every vertex, the supremum over the common ancestors of two
vertices of `lam` is `lam v` on the diagonal and `lam 0 = 0` off it. -/

public section

namespace IntermittentField.Corollaries.LLN

theorem iSup_ancestors_star (p : Fin 3 → Fin 3) (hp : ∀ x, p x = 0) (lam : Fin 3 → ℝ)
    (h0 : lam 0 = 0) (hnn : ∀ j, 0 ≤ lam j) (v w : Fin 3) :
    (⨆ u : {u : Fin 3 // (∃ k : ℕ, p^[k] v = u) ∧ ∃ k : ℕ, p^[k] w = u}, lam u) =
      if v = w then lam v else 0 := by
  have hanc : ∀ x u : Fin 3, (∃ k : ℕ, p^[k] x = u) ↔ u = x ∨ u = 0 := fun x u ↦ by
    constructor
    · rintro ⟨k, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (by rw [Function.iterate_succ_apply']; exact hp _)
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, hp x⟩
  have ht : 0 ≤ (if v = w then lam v else 0) := by split_ifs <;> simp [hnn]
  have hne : Nonempty {u : Fin 3 // (∃ k : ℕ, p^[k] v = u) ∧ ∃ k : ℕ, p^[k] w = u} :=
    ⟨⟨0, (hanc v 0).2 (Or.inr rfl), (hanc w 0).2 (Or.inr rfl)⟩⟩
  refine le_antisymm (ciSup_le fun ⟨u, hu1, hu2⟩ ↦ ?_) ?_
  · rcases (hanc v u).1 hu1 with rfl | rfl
    · rcases (hanc w u).1 hu2 with rfl | rfl
      · simp
      · simp [h0]
    · simpa [h0] using ht
  · by_cases hvw : v = w
    · subst hvw
      exact le_ciSup_of_le (Set.finite_range _).bddAbove
        ⟨v, (hanc v v).2 (Or.inl rfl), (hanc v v).2 (Or.inl rfl)⟩ (by simp)
    · simp only [hvw, ite_false]
      exact le_ciSup_of_le (Set.finite_range _).bddAbove
        ⟨0, (hanc v 0).2 (Or.inr rfl), (hanc w 0).2 (Or.inr rfl)⟩ (by simp [h0])

end IntermittentField.Corollaries.LLN
