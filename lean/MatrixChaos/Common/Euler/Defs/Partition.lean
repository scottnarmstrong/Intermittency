module

public import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Sort

/-! # Partitions of `[0, Λ]` for Euler products

A partition `0 = π₀ < π₁ < ⋯ < π_n = Λ` is a strictly increasing list of times
(`sections/06-pf-brownian.tex`, Step 2). This file provides the predicate, the mesh, the uniform
partitions of (e.bm.mesh), concatenation and splitting at a point, induction on the last step, and
common refinements.
-/

public section

open scoped NNReal

namespace MatrixChaos

/-- A partition `0 = π₀ < π₁ < ⋯ < π_n = Λ`, as a list. -/
@[expose] def IsPartition (Λ : ℝ≥0) (π : List ℝ≥0) : Prop :=
  π.head? = some 0 ∧ π.getLast? = some Λ ∧ π.Pairwise (· < ·)

/-- The mesh of a partition: the largest difference of consecutive times. -/
@[expose] noncomputable def mesh (π : List ℝ≥0) : ℝ≥0 :=
  ((π.zip π.tail).map fun p => p.2 - p.1).foldr max 0

/-- The partition of `[0, T]` into `N` equal subintervals. -/
@[expose] noncomputable def uniformPartition (T : ℝ≥0) (N : ℕ) : List ℝ≥0 :=
  (List.range (N + 1)).map fun j : ℕ => (j : ℝ≥0) * T / N

/-! ### Consecutive pairs and the mesh -/

/-- The consecutive pairs of a list cut at `s` are those of the two pieces. -/
theorem partition_zip_tail_append_cons {α : Type*} (l r : List α) (s : α) :
    (l ++ s :: r).zip (l ++ s :: r).tail =
      (l ++ [s]).zip (l ++ [s]).tail ++ (s :: r).zip r := by
  induction l with
  | nil => simp
  | cons a l ih => cases l <;> simp_all

/-- The mesh is at most `c` if and only if every step is. -/
theorem mesh_le_iff {π : List ℝ≥0} {c : ℝ≥0} :
    mesh π ≤ c ↔ ∀ p ∈ π.zip π.tail, p.2 - p.1 ≤ c := by
  have key : ∀ l : List ℝ≥0, l.foldr max 0 ≤ c ↔ ∀ x ∈ l, x ≤ c := by
    intro l
    induction l <;> simp_all
  rw [mesh, key, List.forall_mem_map]

/-- Every step of a partition is at most its mesh. -/
theorem sub_le_mesh {π : List ℝ≥0} {p : ℝ≥0 × ℝ≥0} (hp : p ∈ π.zip π.tail) : p.2 - p.1 ≤ mesh π :=
  mesh_le_iff.1 le_rfl p hp

/-- The mesh of a list with one time vanishes. -/
@[simp] theorem mesh_singleton (a : ℝ≥0) : mesh [a] = 0 := rfl

/-- The mesh, one step at a time. -/
@[simp] theorem mesh_cons_cons (a b : ℝ≥0) (π : List ℝ≥0) :
    mesh (a :: b :: π) = max (b - a) (mesh (b :: π)) := rfl

/-- The mesh of a list cut at `s`. -/
theorem mesh_append_cons (l r : List ℝ≥0) (s : ℝ≥0) :
    mesh (l ++ s :: r) = max (mesh (l ++ [s])) (mesh (s :: r)) := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [max_le_iff, mesh_le_iff, mesh_le_iff, mesh_le_iff, partition_zip_tail_append_cons l r s,
    List.forall_mem_append, List.tail_cons]

/-- The mesh is invariant under translation of the times. -/
theorem mesh_map_add (s : ℝ≥0) (π : List ℝ≥0) : mesh (π.map (s + ·)) = mesh π := by
  simp [mesh, ← List.map_tail, List.zip_map, Function.comp_def, add_tsub_add_eq_tsub_left]

/-! ### Basic facts on partitions -/

namespace IsPartition

variable {Λ s : ℝ≥0} {π π' : List ℝ≥0}

/-- The initial time belongs to the partition. -/
theorem zero_mem (h : IsPartition Λ π) : (0 : ℝ≥0) ∈ π := List.mem_of_head? h.1

/-- The final time belongs to the partition. -/
theorem last_mem (h : IsPartition Λ π) : Λ ∈ π := List.mem_of_getLast? h.2.1

/-- The times of a partition of `[0, Λ]` are at most `Λ`. -/
theorem le_of_mem (h : IsPartition Λ π) {t : ℝ≥0} (ht : t ∈ π) : t ≤ Λ := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h.2.1
  rcases List.mem_append.1 ht with ht | ht
  · exact ((List.pairwise_append.1 h.2.2).2.2 t ht Λ (by simp)).le
  · exact (List.mem_singleton.1 ht).le

/-- A partition begins with `0`. -/
theorem eq_zero_cons (h : IsPartition Λ π) : π = 0 :: π.tail :=
  (List.cons_head?_tail h.1).symm

/-- Concatenation: a partition of `[0, s]` followed by a partition of `[0, Λ]` translated by `s`
is a partition of `[0, s + Λ]`. -/
theorem append (h : IsPartition s π) (h' : IsPartition Λ π') :
    IsPartition (s + Λ) (π ++ π'.tail.map (s + ·)) := by
  obtain ⟨t, rfl⟩ : ∃ t, π' = 0 :: t := ⟨_, h'.eq_zero_cons⟩
  obtain ⟨-, hlast, hsort⟩ := h'
  rw [List.pairwise_cons] at hsort
  refine ⟨by simp [h.1], ?_, List.pairwise_append.2 ⟨h.2.2, ?_, fun a ha b hb => ?_⟩⟩
  · rw [List.tail_cons, List.getLast?_append, List.getLast?_map]
    rw [List.getLast?_cons] at hlast
    cases ht : t.getLast? <;> simp_all [h.2.1]
  · exact hsort.2.map _ fun _ _ hab => add_lt_add_right hab s
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact (h.le_of_mem ha).trans_lt (lt_add_of_pos_right s (hsort.1 x hx))

/-- The mesh of a concatenation. -/
theorem mesh_append (h : IsPartition s π) (h' : IsPartition Λ π') :
    mesh (π ++ π'.tail.map (s + ·)) = max (mesh π) (mesh π') := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h.2.1
  have e : s :: π'.tail.map (s + ·) = π'.map (s + ·) := by
    conv_rhs => rw [h'.eq_zero_cons]
    simp
  rw [List.append_assoc, List.singleton_append, mesh_append_cons, e, mesh_map_add]

/-- Splitting a partition at one of its times `s`: it is a partition of `[0, s]` followed by a
partition of `[0, Λ - s]` translated by `s`. -/
theorem exists_append_of_mem (h : IsPartition Λ π) (hs : s ∈ π) :
    ∃ π₁ π₂ : List ℝ≥0, IsPartition s π₁ ∧ IsPartition (Λ - s) π₂ ∧
      π = π₁ ++ π₂.tail.map (s + ·) := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hs
  obtain ⟨hhead, hlast, hsort⟩ := h
  have hr : ∀ x ∈ r, s < x :=
    (List.pairwise_cons.1 (List.pairwise_append.1 hsort).2.1).1
  have hsr : r.map ((s + ·) ∘ (· - s)) = r := by
    conv_rhs => rw [← List.map_id r]
    exact List.map_congr_left fun x hx => add_tsub_cancel_of_le (hr x hx).le
  refine ⟨l ++ [s], (s :: r).map (· - s), ⟨?_, by simp, ?_⟩, ⟨by simp, ?_, ?_⟩, ?_⟩
  · cases l <;> simpa using hhead
  · exact hsort.sublist (by simp)
  · have : (s :: r).getLast? = some Λ := by
      rw [List.getLast?_append] at hlast
      cases hc : (s :: r).getLast? <;> simp_all
    rw [List.getLast?_map, this, Option.map_some]
  · refine List.pairwise_map.2 ((List.pairwise_append.1 hsort).2.1.imp_of_mem ?_)
    intro a b ha _ hab
    have : s ≤ a := by
      rcases List.mem_cons.1 ha with rfl | ha
      exacts [le_rfl, (hr a ha).le]
    exact tsub_lt_tsub_right_of_le this hab
  · rw [List.map_cons, List.tail_cons, List.map_map, hsr, List.append_assoc, List.singleton_append]

/-- Adding one step at the end. -/
theorem concat (h : IsPartition s π) (hs : s < Λ) : IsPartition Λ (π ++ [Λ]) := by
  have h' : IsPartition (Λ - s) [0, Λ - s] := ⟨rfl, rfl, by simpa using hs⟩
  simpa [add_tsub_cancel_of_le hs.le] using h.append h'

/-- Induction on a partition, one step at a time. -/
@[elab_as_elim]
theorem induction {motive : ℝ≥0 → List ℝ≥0 → Prop} (zero : motive 0 [0])
    (step : ∀ (a b : ℝ≥0) (π : List ℝ≥0), IsPartition a π → a < b → motive a π →
      motive b (π ++ [b]))
    (h : IsPartition Λ π) : motive Λ π := by
  induction π using List.reverseRecOn generalizing Λ with
  | nil => exact absurd h.1 (by simp)
  | append_singleton l x ih =>
    obtain rfl : x = Λ := by simpa using h.2.1
    cases hl : l.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.1 hl
      obtain rfl : x = 0 := by simpa using h.1
      exact zero
    | some a =>
      have hne : l ≠ [] := by rintro rfl; simp at hl
      have ha : IsPartition a l :=
        ⟨by simpa [List.head?_append_of_ne_nil _ hne] using h.1, hl,
          (List.pairwise_append.1 h.2.2).1⟩
      exact step a x l ha
        ((List.pairwise_append.1 h.2.2).2.2 a (List.mem_of_getLast? hl) x (by simp)) (ih ha)

/-- Two partitions of `[0, Λ]` have a common refinement. -/
theorem exists_common_refinement (h : IsPartition Λ π) (h' : IsPartition Λ π') :
    ∃ ρ : List ℝ≥0, IsPartition Λ ρ ∧ (∀ t ∈ π, t ∈ ρ) ∧ ∀ t ∈ π', t ∈ ρ := by
  set F := π.toFinset ∪ π'.toFinset
  have hmem : ∀ t, t ∈ F.sort (· ≤ ·) ↔ t ∈ π ∨ t ∈ π' := by simp [F]
  have hsort : (F.sort (· ≤ ·)).Pairwise (· < ·) := (F.sortedLT_sort).pairwise
  have hle : ∀ t ∈ F.sort (· ≤ ·), t ≤ Λ := fun t ht =>
    ((hmem t).1 ht).elim h.le_of_mem h'.le_of_mem
  have h0 : (0 : ℝ≥0) ∈ F.sort (· ≤ ·) := (hmem _).2 (.inl h.zero_mem)
  have hΛ : Λ ∈ F.sort (· ≤ ·) := (hmem _).2 (.inl h.last_mem)
  refine ⟨F.sort (· ≤ ·), ⟨?_, ?_, hsort⟩, fun t ht => (hmem t).2 (.inl ht),
    fun t ht => (hmem t).2 (.inr ht)⟩
  · generalize F.sort (· ≤ ·) = ρ at hsort h0
    cases ρ with
    | nil => simp at h0
    | cons a ρ =>
      rcases List.mem_cons.1 h0 with rfl | h0
      · rfl
      · exact absurd ((List.pairwise_cons.1 hsort).1 0 h0) not_lt_zero
  · generalize F.sort (· ≤ ·) = ρ at hsort hΛ hle
    rcases List.eq_nil_or_concat ρ with rfl | ⟨l, a, rfl⟩
    · simp at hΛ
    · rw [List.concat_eq_append] at *
      rcases List.mem_append.1 hΛ with hΛ | hΛ
      · exact absurd ((List.pairwise_append.1 hsort).2.2 Λ hΛ a (by simp))
          (hle a (by simp)).not_gt
      · simp [List.mem_singleton.1 hΛ]

end IsPartition

/-! ### Uniform partitions -/

/-- The consecutive pairs of a uniform partition. -/
theorem zip_tail_uniformPartition (T : ℝ≥0) (N : ℕ) :
    (uniformPartition T N).zip (uniformPartition T N).tail =
      (List.range N).map fun j : ℕ => (j * T / N, (j + 1) * T / N) := by
  refine List.ext_getElem (by simp [uniformPartition]) fun i _ _ => ?_
  simp [uniformPartition]

/-- The uniform partition with `N ≥ 1` steps of `[0, T]`, `T > 0`, is a partition. -/
theorem isPartition_uniformPartition {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    IsPartition T (uniformPartition T N) := by
  have hN' : (0 : ℝ≥0) < N := Nat.cast_pos.2 hN
  refine ⟨by simp [uniformPartition, List.range_succ_eq_map], ?_, ?_⟩
  · simp [uniformPartition, List.range_succ, mul_div_cancel_left₀ T hN'.ne']
  · refine List.pairwise_lt_range.map _ fun i j hij => ?_
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hT) hN'

/-- The mesh of the uniform partition is `T / N`. -/
theorem mesh_uniformPartition (T : ℝ≥0) {N : ℕ} (hN : 0 < N) :
    mesh (uniformPartition T N) = T / N := by
  have key : ∀ j : ℕ, ((j : ℝ≥0) + 1) * T / N - j * T / N = T / N := fun j => by
    rw [add_one_mul, add_div, add_tsub_cancel_left]
  refine le_antisymm (mesh_le_iff.2 fun p hp => ?_) ?_
  · rw [zip_tail_uniformPartition] at hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact (key j).le
  · refine (key 0).ge.trans (sub_le_mesh (p := (_, _)) ?_)
    rw [zip_tail_uniformPartition]
    exact List.mem_map.2 ⟨0, List.mem_range.2 hN, rfl⟩

end MatrixChaos
