module

public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Quotient

/-! # The classes of the continuing marks (Step 2 of Lemma 9.2, `06:66-68`)

From the relation `near` (`gnsplit_config`) of `k` marks: the continuing marks (those with `¬ near i i`)
are enumerated by `e : Fin k' → Fin k`, the relation `¬ near` is an equivalence on them, and its classes
`𝔠` (an index type `ι`) are enumerated by `mem c : Fin (j c) → Fin k'` with the representative `rep c = mem c 0`,
in the form that `gnsplit_step4` takes. No class has `k` elements (`gnsplit_exists_near`). -/

public section

namespace IntermittentField

/-- The classes of the continuing marks. -/
theorem gnsplit_exists_classes {k : ℕ} (near : Fin k → Fin k → Prop) (hsymm : ∀ i j, near i j → near j i)
    (htrans : ∀ i j j', ¬ near i j → ¬ near j j' → ¬ near i j')
    (hex : ∀ i, ∃ j, near i j) :
    ∃ (k' : ℕ) (e : Fin k' → Fin k), Function.Injective e ∧ (∀ i, i ∈ Set.range e ↔ ¬ near i i) ∧
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (cl : Fin k' → ι) (rep : ι → Fin k')
        (j : ι → ℕ) (mem : ∀ c, Fin (j c) → Fin k'), (∀ c, j c < k) ∧ (∀ c, cl (rep c) = c) ∧
        (∀ c a, cl (mem c a) = c) ∧ (∀ i, ∃ a, mem (cl i) a = i) ∧
        (∀ c, ∃ h : 0 < j c, mem c ⟨0, h⟩ = rep c) ∧ (∀ c, Function.Injective (mem c)) ∧
        (∀ a b, cl a = cl b ↔ ¬ near (e a) (e b)) := by
  classical
  set S := {i : Fin k // ¬ near i i} with hS
  set k' := Fintype.card S
  set e : Fin k' → Fin k := fun a ↦ ((Fintype.equivFin S).symm a).1 with he
  have hinj : Function.Injective e := fun a b hab ↦
    (Fintype.equivFin S).symm.injective (Subtype.ext hab)
  have hcont : ∀ a, ¬ near (e a) (e a) := fun a ↦ ((Fintype.equivFin S).symm a).2
  let st : Setoid (Fin k') := ⟨fun a b ↦ ¬ near (e a) (e b), ⟨fun a ↦ hcont a,
    fun {a b} h hb ↦ h (hsymm _ _ hb), fun {a b c} h1 h2 ↦ htrans _ _ _ h1 h2⟩⟩
  let ι := Quotient st
  let cl : Fin k' → ι := Quotient.mk st
  have hcl : ∀ a b, cl a = cl b ↔ ¬ near (e a) (e b) := fun a b ↦ Quotient.eq (r := st)
  let mem : ∀ c : ι, Fin (Fintype.card {a // cl a = c}) → Fin k' := fun c t ↦
    ((Fintype.equivFin {a // cl a = c}).symm t).1
  have hpos : ∀ c : ι, 0 < Fintype.card {a // cl a = c} := fun c ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    exact Fintype.card_pos_iff.2 ⟨⟨a, rfl⟩⟩
  refine ⟨k', e, hinj, fun i ↦ ⟨?_, fun hi ↦ ?_⟩, ι, inferInstance, inferInstance, cl,
    fun c ↦ mem c ⟨0, hpos c⟩, fun c ↦ Fintype.card {a // cl a = c}, mem, fun c ↦ ?_, fun c ↦ ?_,
    fun c a ↦ ((Fintype.equivFin {a // cl a = c}).symm a).2, fun i ↦ ?_, fun c ↦ ⟨hpos c, rfl⟩,
    fun c s t h ↦ (Fintype.equivFin {a // cl a = c}).symm.injective (Subtype.ext h), hcl⟩
  · rintro ⟨a, rfl⟩
    exact hcont a
  · exact ⟨(Fintype.equivFin S) ⟨i, hi⟩, by simp [he]⟩
  · -- a class has fewer than `k` elements: a mark near a member is not the image of the class
    obtain ⟨a₀, rfl⟩ := Quotient.exists_rep c
    obtain ⟨i₁, hi₁⟩ := hex (e a₀)
    have hne : ∀ x : {a // cl a = Quotient.mk st a₀}, e x.1 ≠ i₁ := fun x h ↦ by
      have := (hcl _ _).1 (x.2.trans rfl)
      exact this (h ▸ hsymm _ _ hi₁)
    calc _ ≤ Fintype.card {i : Fin k // i ≠ i₁} := Fintype.card_le_of_injective
          (fun x ↦ ⟨e x.1, hne x⟩) fun x y hxy ↦ Subtype.ext (hinj (by simpa using congrArg Subtype.val hxy))
      _ < Fintype.card (Fin k) := Fintype.card_subtype_lt (p := fun i ↦ i ≠ i₁) (x := i₁) (by simp)
      _ = k := Fintype.card_fin k
  · exact ((Fintype.equivFin {a // cl a = c}).symm _).2
  · exact ⟨(Fintype.equivFin {a // cl a = cl i}).toFun ⟨i, rfl⟩, by simp [mem]⟩

end IntermittentField
