module

public import LagrangianIntermittency.Ext.Floor.Layer.Lattice
public import AnomalousScaling.Exports.LagrangianP2
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.ZMod.Basic

/-! # The external vertex boundary of a lattice set

The square argument from Step 2 of Lemma 9.3 of `sections/06-floor.tex`:
a class of cut edges has zero parity on closed lattice walks. -/

public section

namespace LagrangianIntermittency.FloorLayer

open SimpleGraph Algsuperdiff.Section5.Percolation

variable {d : ℕ}

private abbrev SiteVec (d : ℕ) := Fin d → ℤ

private def unitStep (a : SiteVec d) : Prop :=
  ∃ (i : Fin d) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ a = Pi.single i ε

private theorem unitStep_adj (u : SiteVec d) {a : SiteVec d} (ha : unitStep a) :
    (floorGrid d).Adj u (u + a) := by
  obtain ⟨i, ε, hε, rfl⟩ := ha
  rcases hε with rfl | rfl
  · exact floorGrid_adj_iff.2 ⟨i, Or.inl rfl⟩
  · exact floorGrid_adj_iff.2 ⟨i, Or.inr rfl⟩

private theorem zmodTwo_add_self (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private def stepParity (F : SiteVec d → SiteVec d → ZMod 2) :
    SiteVec d → List (SiteVec d) → ZMod 2
  | _, [] => 0
  | u, a :: as => F u (u + a) + stepParity F (u + a) as

private theorem stepParity_perm (F : SiteVec d → SiteVec d → ZMod 2)
    (hsquare : ∀ u a b, unitStep a → unitStep b →
      F u (u + a) + F (u + a) (u + a + b) =
        F u (u + b) + F (u + b) (u + b + a))
    {as bs : List (SiteVec d)} (h : as.Perm bs) :
    ∀ u, (∀ a ∈ as, unitStep a) → stepParity F u as = stepParity F u bs := by
  induction h with
  | nil => intros; rfl
  | cons a _ ih =>
    intro u hu
    simp only [stepParity, ih (u + a) (fun b hb ↦ hu b (List.mem_cons_of_mem _ hb))]
  | swap a b as =>
    intro u hu
    have ha := hu a (by simp)
    have hb := hu b (by simp)
    simp only [stepParity, ← add_assoc]
    rw [hsquare u b a hb ha, add_right_comm u b a]
  | trans p q hp hq =>
    intro u hu
    exact (hp u hu).trans (hq u (fun a ha ↦ hu a (p.mem_iff.2 ha)))

private theorem coordinate_sum (as : List (SiteVec d)) (i : Fin d) :
    as.sum i = (as.map fun a ↦ a i).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.sum_cons, Pi.add_apply, List.map_cons, ih]

private theorem inverse_mem_of_sum_eq_zero {a : SiteVec d} {as : List (SiteVec d)}
    (ha : unitStep a) (has : ∀ b ∈ as, unitStep b) (hs : a + as.sum = 0) : -a ∈ as := by
  classical
  by_contra hn
  obtain ⟨i, ε, hε, rfl⟩ := ha
  have ha : ε * ε = 1 := by rcases hε with rfl | rfl <;> decide
  have hnonneg : 0 ≤ (as.map fun b ↦ ε * b i).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, δ, hδ, rfl⟩ := has b hb
    by_cases hij : i = j
    · subst j
      have hne : δ ≠ -ε := by
        intro heq
        have hsingle : Pi.single i (-ε) = -(Pi.single i ε : SiteVec d) := by
          ext k
          by_cases hki : k = i <;> simp [hki, Pi.single_eq_of_ne]
        apply hn
        rwa [heq, hsingle] at hb
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
        simp_all
    · simp [Pi.single_eq_of_ne hij]
  rw [List.sum_map_mul_left, ← coordinate_sum] at hnonneg
  have hi := congrFun hs i
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at hi
  rw [show as.sum i = -ε by omega, mul_neg, ha] at hnonneg
  omega

private theorem pathParity_zero (F : SiteVec d → SiteVec d → ZMod 2)
    (hsymm : ∀ u v, F u v = F v u)
    (hsquare : ∀ u a b, unitStep a → unitStep b →
      F u (u + a) + F (u + a) (u + a + b) =
        F u (u + b) + F (u + b) (u + b + a))
    (as : List (SiteVec d)) (u : SiteVec d) (hu : ∀ a ∈ as, unitStep a)
    (hzero : as.sum = 0) : stepParity F u as = 0 := by
  classical
  match as with
  | [] => rfl
  | a :: as =>
    have hmem : -a ∈ as :=
      inverse_mem_of_sum_eq_zero (hu a (List.mem_cons_self ..))
        (fun b hb ↦ hu b (List.mem_cons_of_mem _ hb)) hzero
    have hp := List.perm_cons_erase hmem
    have hp' := hp.cons a
    have hsum : (as.erase (-a)).sum = 0 := by
      have he := hp'.sum_eq
      rw [hzero] at he
      simpa only [List.sum_cons, ← add_assoc, add_neg_cancel, zero_add, eq_comm] using he
    rw [stepParity_perm F hsquare hp' u hu]
    simp only [stepParity, add_neg_cancel_right]
    rw [hsymm (u + a) u, ← add_assoc, zmodTwo_add_self, zero_add]
    exact pathParity_zero F hsymm hsquare (as.erase (-a)) u
      (fun b hb ↦ hu b (List.mem_cons_of_mem _ (List.mem_of_mem_erase hb))) hsum
termination_by as.length
decreasing_by
  have := hp.length_eq
  simp only [List.length_cons] at *
  omega

private def walkParity (F : SiteVec d → SiteVec d → ZMod 2) :
    {u v : SiteVec d} → (floorGrid d).Walk u v → ZMod 2
  | _, _, .nil => 0
  | u, _, @Walk.cons _ _ _ w _ _ p => F u w + walkParity F p

private theorem walkParity_append (F : SiteVec d → SiteVec d → ZMod 2) {u v w : SiteVec d}
    (p : (floorGrid d).Walk u v) (q : (floorGrid d).Walk v w) :
    walkParity F (p.append q) = walkParity F p + walkParity F q := by
  induction p with
  | nil => simp [Walk.nil_append, walkParity]
  | cons h p ih => simp only [Walk.cons_append, walkParity, ih, add_assoc]

private theorem walkParity_steps (F : SiteVec d → SiteVec d → ZMod 2)
    {u v : SiteVec d} (p : (floorGrid d).Walk u v) :
    ∃ as : List (SiteVec d), (∀ a ∈ as, unitStep a) ∧ u + as.sum = v ∧
      walkParity F p = stepParity F u as := by
  induction p with
  | nil => exact ⟨[], by simp [walkParity, stepParity]⟩
  | @cons u w v h p ih =>
    obtain ⟨as, has, hsum, hpar⟩ := ih
    obtain ⟨i, hi⟩ := floorGrid_adj_iff.1 h
    obtain ⟨ε, hε, hw⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ w = u + Pi.single i ε :=
      hi.elim (fun h ↦ ⟨1, Or.inl rfl, h⟩) (fun h ↦ ⟨-1, Or.inr rfl, h⟩)
    refine ⟨Pi.single i ε :: as, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨i, ε, hε, rfl⟩
      · exact has a ha
    · rw [List.sum_cons, ← add_assoc, ← hw, hsum]
    · simp only [walkParity, stepParity, ← hw, hpar]

private theorem walkParity_closed (F : SiteVec d → SiteVec d → ZMod 2)
    (hsymm : ∀ u v, F u v = F v u)
    (hsquare : ∀ u a b, unitStep a → unitStep b →
      F u (u + a) + F (u + a) (u + a + b) =
        F u (u + b) + F (u + b) (u + b + a))
    {u : SiteVec d} (p : (floorGrid d).Walk u u) : walkParity F p = 0 := by
  obtain ⟨as, has, hsum, hpar⟩ := walkParity_steps F p
  rw [hpar]
  exact pathParity_zero F hsymm hsquare as u has (add_left_cancel (hsum.trans (add_zero u).symm))

/-- External nearest-neighbour vertex boundary, `∂𝒫`. -/
@[expose] def floorBoundary (P : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {w | w ∉ P ∧ ∃ v ∈ P, (floorGrid d).Adj v w}

/-- The star-neighbour graph, given by sup distance one. -/
@[expose] def floorStar (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj u v := siteDist u v = 1
  symm := ⟨fun u v h ↦ (siteDist_comm v u).trans h⟩
  loopless := ⟨by simp [siteDist_self]⟩

private abbrev Edge (d : ℕ) := SiteVec d × SiteVec d

private noncomputable def orient (P : Set (SiteVec d)) (u v : SiteVec d) : Edge d := by
  classical
  exact if u ∈ P then (u, v) else (v, u)

private abbrev isCut (P : Set (SiteVec d)) (e : Edge d) : Prop :=
  e.1 ∈ P ∧ e.2 ∉ P ∧ (floorGrid d).Adj e.1 e.2

private def crosses (P : Set (SiteVec d)) (u v : SiteVec d) : Prop :=
  (u ∈ P ∧ v ∉ P) ∨ (v ∈ P ∧ u ∉ P)

private theorem orient_swap {P : Set (SiteVec d)} {u v : SiteVec d} (h : crosses P u v) :
    orient P u v = orient P v u := by
  rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> simp [orient, hu, hv]

private theorem isCut_orient {P : Set (SiteVec d)} {u v : SiteVec d}
    (hc : crosses P u v) (ha : (floorGrid d).Adj u v) : isCut P (orient P u v) := by
  rcases hc with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · simpa [isCut, orient, hu, hv] using ha
  · simpa [isCut, orient, hu, hv] using ha.symm

private noncomputable def squareEdges (P : Set (SiteVec d)) (u a b : SiteVec d) : List (Edge d) :=
  [orient P u (u + a), orient P (u + a) (u + a + b),
    orient P u (u + b), orient P (u + b) (u + b + a)]

private def squareLink (P : Set (SiteVec d)) (e f : Edge d) : Prop :=
  isCut P e ∧ isCut P f ∧
  ∃ (u : SiteVec d) (i j : Fin d) (ε δ : ℤ),
    i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
    e ∈ squareEdges P u (Pi.single i ε) (Pi.single j δ) ∧
    f ∈ squareEdges P u (Pi.single i ε) (Pi.single j δ)

private abbrev edgeClass (P : Set (SiteVec d)) := Relation.ReflTransGen (squareLink P)

private noncomputable def classParity (P : Set (SiteVec d)) (e : Edge d)
    (u v : SiteVec d) : ZMod 2 := by
  classical
  exact if crosses P u v ∧ edgeClass P e (orient P u v) then 1 else 0

private theorem classParity_symm (P : Set (SiteVec d)) (e : Edge d) (u v : SiteVec d) :
    classParity P e u v = classParity P e v u := by
  classical
  by_cases h : crosses P u v
  · rw [classParity, classParity, ← orient_swap h]
    simp only [h, show crosses P v u from h.symm, true_and]
  · have h' : ¬ crosses P v u := fun h' ↦ h h'.symm
    simp [classParity, h, h']

private noncomputable def side (P : Set (SiteVec d)) (u : SiteVec d) : ZMod 2 := by
  classical
  exact if u ∈ P then 1 else 0

private theorem side_add (P : Set (SiteVec d)) (u v : SiteVec d) :
    side P u + side P v = @ite (ZMod 2) (crosses P u v) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;>
    simp [side, crosses, hu, hv, zmodTwo_add_self]

private theorem squareParity (P : Set (SiteVec d)) (e : Edge d) (u : SiteVec d)
    (i j : Fin d) (ε δ : ℤ) (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = 1 ∨ δ = -1) :
    let a : SiteVec d := Pi.single i ε
    let b : SiteVec d := Pi.single j δ
    classParity P e u (u + a) + classParity P e (u + a) (u + a + b) =
      classParity P e u (u + b) + classParity P e (u + b) (u + b + a) := by
  classical
  let a : SiteVec d := Pi.single i ε
  let b : SiteVec d := Pi.single j δ
  let es := squareEdges P u a b
  let t : ZMod 2 := if ∃ f ∈ es, isCut P f ∧ edgeClass P e f then 1 else 0
  have hedge {x y : SiteVec d} (ha : (floorGrid d).Adj x y) (hm : orient P x y ∈ es) :
      classParity P e x y = t * (side P x + side P y) := by
    rw [side_add]
    by_cases hc : crosses P x y
    · have hcut := isCut_orient hc ha
      have heq : edgeClass P e (orient P x y) ↔
          ∃ f ∈ es, isCut P f ∧ edgeClass P e f := by
        constructor
        · intro h
          exact ⟨_, hm, hcut, h⟩
        · rintro ⟨f, hf, hcf, he⟩
          exact he.tail ⟨hcf, hcut, u, i, j, ε, δ, hij, hε, hδ, hf, hm⟩
      simp only [hc, ite_true, mul_one, classParity, true_and, t, heq]
    · simp [classParity, hc]
  have ha : unitStep a := ⟨i, ε, hε, rfl⟩
  have hb : unitStep b := ⟨j, δ, hδ, rfl⟩
  change _ = _ + classParity P e (u + b) (u + b + a)
  rw [hedge (unitStep_adj u ha) (by simp [es, squareEdges]),
    hedge (unitStep_adj (u + a) hb) (by simp [es, squareEdges]),
    hedge (unitStep_adj u hb) (by simp [es, squareEdges]),
    hedge (unitStep_adj (u + b) ha) (by simp [es, squareEdges]),
    ← mul_add, ← mul_add, add_right_comm u b a]
  simp only [← add_assoc, add_assoc (side P u), zmodTwo_add_self, add_zero]

private theorem classParity_square (P : Set (SiteVec d)) (e : Edge d)
    (u a b : SiteVec d) (ha : unitStep a) (hb : unitStep b) :
    classParity P e u (u + a) + classParity P e (u + a) (u + a + b) =
      classParity P e u (u + b) + classParity P e (u + b) (u + b + a) := by
  obtain ⟨i, ε, hε, rfl⟩ := ha
  obtain ⟨j, δ, hδ, rfl⟩ := hb
  by_cases hij : i = j
  · subst j
    have hsign : ε = δ ∨ δ = -ε := by
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
    rcases hsign with rfl | rfl
    · rfl
    · have hneg : Pi.single i (-ε) = -(Pi.single i ε : SiteVec d) := by
        ext k
        by_cases hki : k = i <;> simp [hki, Pi.single_eq_of_ne]
      simp only [hneg, add_neg_cancel_right, neg_add_cancel_right,
        classParity_symm P e (u + (Pi.single i ε : SiteVec d)) u,
        classParity_symm P e (u + -(Pi.single i ε : SiteVec d)) u, zmodTwo_add_self, zmodTwo_add_self]
  · exact squareParity P e u i j ε δ hij hε hδ

private theorem walkParity_induced (F : SiteVec d → SiteVec d → ZMod 2)
    (S : Set (SiteVec d)) (h : ∀ u ∈ S, ∀ v ∈ S, F u v = 0)
    {u v : S} (p : ((floorGrid d).induce S).Walk u v) :
    walkParity F (p.map (Embedding.induce (G := floorGrid d) S).toHom) = 0 := by
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
    change F u.1 w.1 + walkParity F (p.map (Embedding.induce (G := floorGrid d) S).toHom) = 0
    rw [h u.1 u.2 w.1 w.2, ih, add_zero]

private theorem classParity_induced (P : Set (SiteVec d)) (e : Edge d)
    (S : Set (SiteVec d)) (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ crosses P u v)
    {u v : S} (p : ((floorGrid d).induce S).Walk u v) :
    walkParity (classParity P e) (p.map (Embedding.induce (G := floorGrid d) S).toHom) = 0 := by
  classical
  exact walkParity_induced _ S (fun u hu v hv ↦ by simp [classParity, hS u hu v hv]) p

private theorem all_cut_edges_in_class (P : Set (SiteVec d))
    (hP : ((floorGrid d).induce P).Preconnected)
    (hO : ((floorGrid d).induce Pᶜ).Preconnected)
    {e f : Edge d} (he : isCut P e) (hf : isCut P f) :
    edgeClass P e f := by
  classical
  by_contra hn
  obtain ⟨p⟩ := hP ⟨e.1, he.1⟩ ⟨f.1, hf.1⟩
  obtain ⟨q⟩ := hO ⟨f.2, hf.2.1⟩ ⟨e.2, he.2.1⟩
  let p' : (floorGrid d).Walk e.1 f.1 := p.map (Embedding.induce (G := floorGrid d) P).toHom
  let q' : (floorGrid d).Walk f.2 e.2 := q.map (Embedding.induce (G := floorGrid d) Pᶜ).toHom
  let loop : (floorGrid d).Walk e.1 e.1 :=
    (p'.append hf.2.2.toWalk).append (q'.append he.2.2.symm.toWalk)
  have hzero := walkParity_closed (classParity P e) (classParity_symm P e)
    (classParity_square P e) loop
  have hp : walkParity (classParity P e) p' = 0 :=
    classParity_induced P e P (fun u hu v hv ↦ by simp [crosses, hu, hv]) p
  have hq : walkParity (classParity P e) q' = 0 :=
    classParity_induced P e Pᶜ (fun u hu v hv ↦ by
      change u ∉ P at hu
      change v ∉ P at hv
      simp [crosses, hu, hv]) q
  have hlast : classParity P e e.2 e.1 = 1 := by
    rw [classParity_symm P e e.2 e.1]
    simp [classParity, crosses, orient, he.1, he.2.1, Relation.ReflTransGen.refl]
  have hmid : classParity P e f.1 f.2 = 0 := by
    simp [classParity, crosses, orient, hf.1, hf.2.1, hn]
  dsimp only [loop] at hzero
  rw [walkParity_append, walkParity_append, walkParity_append, hp, hq, zero_add, zero_add] at hzero
  change (classParity P e f.1 f.2 + 0) + (classParity P e e.2 e.1 + 0) = 0 at hzero
  rw [hmid, hlast, add_zero, add_zero, zero_add] at hzero
  exact one_ne_zero hzero

private theorem square_vertex_bound {P : Set (SiteVec d)} {e : Edge d}
    {u : SiteVec d} {i j : Fin d} {ε δ : ℤ} (hij : i ≠ j)
    (he : e ∈ squareEdges P u (Pi.single i ε) (Pi.single j δ)) (k : Fin d) :
    u k + min 0 ((Pi.single i ε : SiteVec d) k + (Pi.single j δ : SiteVec d) k) ≤ e.2 k ∧
      e.2 k ≤ u k + max 0 ((Pi.single i ε : SiteVec d) k + (Pi.single j δ : SiteVec d) k) := by
  classical
  let a : SiteVec d := Pi.single i ε
  let b : SiteVec d := Pi.single j δ
  have horient (x y : SiteVec d) : (orient P x y).2 = x ∨ (orient P x y).2 = y := by
    by_cases h : x ∈ P <;> simp [orient, h]
  have hvertex : e.2 = u ∨ e.2 = u + a ∨ e.2 = u + b ∨ e.2 = u + a + b := by
    change e ∈ squareEdges P u a b at he
    simp only [squareEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (horient _ _).imp_right Or.inl
    · exact (horient _ _).elim (fun h ↦ Or.inr (Or.inl h))
        (fun h ↦ Or.inr (Or.inr (Or.inr h)))
    · exact (horient _ _).imp_right (fun h ↦ Or.inr (Or.inl h))
    · exact (horient _ _).elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
        (fun h ↦ Or.inr (Or.inr (Or.inr (h.trans (add_right_comm u b a)))))
  change u k + min 0 (a k + b k) ≤ e.2 k ∧ e.2 k ≤ u k + max 0 (a k + b k)
  have hcoord : a k = 0 ∨ b k = 0 := by
    by_cases hki : k = i
    · exact Or.inr (Pi.single_eq_of_ne (hki.trans_ne hij) _)
    · exact Or.inl (Pi.single_eq_of_ne hki _)
  have hmin := min_le_right 0 (a k + b k)
  have hmax := le_max_right 0 (a k + b k)
  rcases hvertex with hv | hv | hv | hv <;> rw [hv] <;>
    (try simp only [Pi.add_apply]) <;> omega

private theorem squareLink_siteDist {P : Set (SiteVec d)} {e f : Edge d}
    (h : squareLink P e f) : siteDist e.2 f.2 ≤ 1 := by
  obtain ⟨_, _, u, i, j, ε, δ, hij, hε, hδ, he, hf⟩ := h
  apply Finset.sup_le
  intro k _
  have hl := square_vertex_bound hij he k
  have hr := square_vertex_bound hij hf k
  have hab : |(Pi.single i ε : SiteVec d) k + (Pi.single j δ : SiteVec d) k| ≤ 1 := by
    by_cases hki : k = i
    · subst k
      rcases hε with rfl | rfl <;> simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst k
        rcases hδ with rfl | rfl <;> simp [Pi.single_eq_of_ne hki]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  obtain ⟨hlower, hupper⟩ := abs_le.1 hab
  omega

private theorem edgeClass_star_reachable {P : Set (SiteVec d)} {e f : Edge d}
    (he : isCut P e) (hf : isCut P f) (h : edgeClass P e f) :
    ((floorStar d).induce (floorBoundary P)).Reachable
      ⟨e.2, he.2.1, e.1, he.1, he.2.2⟩ ⟨f.2, hf.2.1, f.1, hf.1, hf.2.2⟩ := by
  induction h with
  | refl => exact Reachable.refl _
  | @tail f g _ hfg ih =>
    apply (ih hfg.1).trans
    by_cases heq : f.2 = g.2
    · have hsub : (⟨f.2, hfg.1.2.1, f.1, hfg.1.1, hfg.1.2.2⟩ :
          floorBoundary P) = ⟨g.2, hf.2.1, g.1, hf.1, hf.2.2⟩ := Subtype.ext heq
      rw [hsub]
    · apply Adj.reachable
      change siteDist f.2 g.2 = 1
      have hpos : siteDist f.2 g.2 ≠ 0 := fun hzero ↦ heq (siteDist_eq_zero_iff.1 hzero)
      exact le_antisymm (squareLink_siteDist hfg) (Nat.one_le_iff_ne_zero.2 hpos)

/-- If both sides of the cut are nearest-neighbour preconnected, its
external vertex boundary is star preconnected. -/
theorem floorBoundary_star_preconnected (P : Set (Fin d → ℤ))
    (hP : ((floorGrid d).induce P).Preconnected)
    (hO : ((floorGrid d).induce Pᶜ).Preconnected) :
    ((floorStar d).induce (floorBoundary P)).Preconnected := by
  rintro ⟨w, hw, v, hv, hvw⟩ ⟨w', hw', v', hv', hvw'⟩
  have he : isCut P (v, w) := ⟨hv, hw, hvw⟩
  have hf : isCut P (v', w') := ⟨hv', hw', hvw'⟩
  exact edgeClass_star_reachable he hf (all_cut_edges_in_class P hP hO he hf)

end LagrangianIntermittency.FloorLayer
