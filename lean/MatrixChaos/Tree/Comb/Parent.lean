module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Option

/-! # Trees given by a parent map on the nonroot vertices -/

public section

namespace MatrixChaos.Tree.Comb

open SimpleGraph

variable {W : Type}

/-- Join each nonroot vertex to its parent. The root is `none`. -/
@[expose] def parentGraph (parent : W → Option W) (hne : ∀ w, parent w ≠ some w) :
    SimpleGraph (Option W) where
  Adj x y := (∃ w, y = some w ∧ parent w = x) ∨ (∃ w, x = some w ∧ parent w = y)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => by
    rintro (⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩) <;> exact hne _ hw⟩

/-- Each child is adjacent to its parent. -/
theorem parentGraph_adj {parent : W → Option W} {hne : ∀ w, parent w ≠ some w} (w : W) :
    (parentGraph parent hne).Adj (parent w) (some w) :=
  Or.inl ⟨w, rfl, rfl⟩

/-- A strictly decreasing natural-valued rank makes the parent graph a finite rooted tree. -/
theorem parentGraph_isTree [Finite W] (parent : W → Option W) (rank : Option W → ℕ)
    (hlt : ∀ w, rank (parent w) < rank (some w)) :
    (parentGraph parent (fun w h => (hlt w).ne (congrArg rank h))).IsTree := by
  classical
  let hne (w : W) (h : parent w = some w) := (hlt w).ne (congrArg rank h)
  let G := parentGraph parent hne
  change G.IsTree
  have reached (x : Option W) : G.Reachable none x := by
    induction x using (measure rank).wf.induction with
    | h x ih =>
      cases x with
      | none => exact .rfl
      | some w =>
        exact (ih (parent w) (hlt w)).trans (parentGraph_adj w).reachable
  let edge (w : W) : G.edgeSet := ⟨s(parent w, some w),
    (SimpleGraph.mem_edgeSet (G := G)).mpr (parentGraph_adj (hne := hne) w)⟩
  have hinj : Function.Injective edge := by
    intro w z he
    have hm : s(parent w, some w) = s(parent z, some z) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp hm with ⟨_, hs⟩ | ⟨h₁, h₂⟩
    · exact Option.some.inj hs
    · exact False.elim ((hlt w).not_gt (h₂ ▸ h₁ ▸ hlt z))
  have hsurj : Function.Surjective edge := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
      have hadj : G.Adj x y := he
      change (∃ w, y = some w ∧ parent w = x) ∨ (∃ w, x = some w ∧ parent w = y) at hadj
      rcases hadj with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
      · exact ⟨w, rfl⟩
      · exact ⟨w, Subtype.ext Sym2.eq_swap⟩
  have := Fintype.ofFinite W
  refine isTree_iff_connected_and_card.mpr ⟨Connected.mk (fun x y =>
    (reached x).symm.trans (reached y)), ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective edge ⟨hinj, hsurj⟩),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

end MatrixChaos.Tree.Comb
