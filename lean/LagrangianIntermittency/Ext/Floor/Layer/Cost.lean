module

public import LagrangianIntermittency.Ext.Floor.Layer.Boundary
import Mathlib.Order.Lattice.Nat

/-! # Site costs and the exterior component

The cost distance counts the sites after the start of a walk. Its sublevel
sets are preconnected. Filling means taking the complement of the exterior
component, as in Step 1 of Lemma 9.3 of `sections/06-floor.tex`. -/

public section

namespace LagrangianIntermittency.FloorLayer

open SimpleGraph Set

variable {d : ℕ}

private abbrev SiteVec (d : ℕ) := Fin d → ℤ

/-- The site charge `𝔠` of the good tested sites. -/
@[expose] noncomputable def floorCost (K₀ K₁ good : Set (Fin d → ℤ)) (u : Fin d → ℤ) : ℕ := by
  classical
  exact if u ∈ K₁ ∪ floorBoundary K₁ ∧ u ∉ K₀ ∧ u ∈ good then 1 else 0

/-- The sum of the charges of the visited sites after the first one. -/
@[expose] def floorWalkCost (c : (Fin d → ℤ) → ℕ) {u v : Fin d → ℤ}
    (p : (floorGrid d).Walk u v) : ℕ :=
  (p.support.tail.map c).sum

/-- The minimum cost `𝔡` of walks starting in the inner set. -/
@[expose] noncomputable def floorCostDistance (K₀ : Set (Fin d → ℤ)) (c : (Fin d → ℤ) → ℕ)
    (v : Fin d → ℤ) : ℕ :=
  sInf {n | ∃ u ∈ K₀, ∃ p : (floorGrid d).Walk u v, floorWalkCost c p = n}

/-- The cost distance is attained by a walk. -/
theorem floorCostDistance_attained (K₀ : Set (Fin d → ℤ)) (hK₀ : K₀.Nonempty)
    (c : (Fin d → ℤ) → ℕ) (v : Fin d → ℤ) :
    ∃ u ∈ K₀, ∃ p : (floorGrid d).Walk u v, floorWalkCost c p = floorCostDistance K₀ c v := by
  obtain ⟨u, hu⟩ := hK₀
  obtain ⟨p⟩ := floorGrid_preconnected d u v
  let A : Set ℕ := {n | ∃ u ∈ K₀, ∃ p : (floorGrid d).Walk u v, floorWalkCost c p = n}
  have hA : A.Nonempty := ⟨floorWalkCost c p, u, hu, p, rfl⟩
  exact Nat.sInf_mem hA

/-- A walk from the inner set bounds the cost distance above. -/
theorem floorCostDistance_le_walkCost {K₀ : Set (Fin d → ℤ)} {c : (Fin d → ℤ) → ℕ}
    {u v : Fin d → ℤ} (hu : u ∈ K₀) (p : (floorGrid d).Walk u v) :
    floorCostDistance K₀ c v ≤ floorWalkCost c p :=
  Nat.sInf_le ⟨u, hu, p, rfl⟩

/-- The distance vanishes on the inner set. -/
theorem floorCostDistance_eq_zero {K₀ : Set (Fin d → ℤ)} (c : (Fin d → ℤ) → ℕ)
    {u : Fin d → ℤ} (hu : u ∈ K₀) : floorCostDistance K₀ c u = 0 :=
  Nat.eq_zero_of_le_zero (floorCostDistance_le_walkCost (c := c) hu Walk.nil)

private theorem floorWalkCost_append (c : SiteVec d → ℕ) {u v w : SiteVec d}
    (p : (floorGrid d).Walk u v) (q : (floorGrid d).Walk v w) :
    floorWalkCost c (p.append q) = floorWalkCost c p + floorWalkCost c q := by
  simp only [floorWalkCost, Walk.tail_support_append, List.map_append, List.sum_append]

/-- Extending a least-cost walk by one edge costs at most the charge at
the new site. -/
theorem floorCostDistance_adj_le {K₀ : Set (Fin d → ℤ)} (hK₀ : K₀.Nonempty)
    (c : (Fin d → ℤ) → ℕ) {v w : Fin d → ℤ} (h : (floorGrid d).Adj v w) :
    floorCostDistance K₀ c w ≤ floorCostDistance K₀ c v + c w := by
  obtain ⟨u, hu, p, hp⟩ := floorCostDistance_attained K₀ hK₀ c v
  have he : floorWalkCost c h.toWalk = c w := by simp [floorWalkCost]
  simpa only [floorWalkCost_append, hp, he] using floorCostDistance_le_walkCost (c := c) hu (p.append h.toWalk)

/-- The sublevel set `ℒ_s` is preconnected. -/
theorem floorCostSublevel_preconnected {K₀ : Set (Fin d → ℤ)}
    (hne : K₀.Nonempty) (hK₀ : ((floorGrid d).induce K₀).Preconnected)
    (c : (Fin d → ℤ) → ℕ) (s : ℕ) :
    ((floorGrid d).induce {v | floorCostDistance K₀ c v ≤ s}).Preconnected := by
  let S : Set (SiteVec d) := {v | floorCostDistance K₀ c v ≤ s}
  have hsub : K₀ ⊆ S := fun _ h ↦ le_of_eq_of_le (floorCostDistance_eq_zero c h) (Nat.zero_le s)
  have hreach (v : S) :
      ∃ u : K₀, ((floorGrid d).induce S).Reachable ⟨u.1, hsub u.2⟩ v := by
    obtain ⟨u, hu, p, hp⟩ := floorCostDistance_attained K₀ hne c v.1
    have hinside : ∀ t ∈ p.support, t ∈ S := by
      intro t ht
      obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.1 ht
      rw [hqr, floorWalkCost_append] at hp
      exact (floorCostDistance_le_walkCost hu q).trans
        ((Nat.le_add_right ..).trans (hp.trans_le v.2))
    exact ⟨⟨u, hu⟩, (p.induce S hinside).reachable⟩
  intro v w
  obtain ⟨u, hu⟩ := hreach v
  obtain ⟨z, hz⟩ := hreach w
  exact hu.symm.trans (((hK₀ u z).map ((floorGrid d).induceHomOfLE hsub).toHom).trans hz)

/-- The union of the components of `Sᶜ` meeting the exterior of `B`.
For a sublevel in the outer cube this is the unique infinite component
`𝒪_s`. -/
@[expose] def floorExterior (B S : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {u | ∃ b : ↥(Sᶜ : Set (Fin d → ℤ)), (b : Fin d → ℤ) ∉ B ∧
    u ∈ Subtype.val '' (((floorGrid d).induce Sᶜ).connectedComponentMk b).supp}

/-- The filled set `𝒫_s` is the complement of the exterior component. -/
@[expose] def floorFill (B S : Set (Fin d → ℤ)) : Set (Fin d → ℤ) := (floorExterior B S)ᶜ

/-- All sites outside the enclosing set are in the exterior. -/
theorem floorExterior_contains {B S : Set (Fin d → ℤ)} (hSB : S ⊆ B) :
    Bᶜ ⊆ floorExterior B S := by
  intro u hu
  let v : ↥(Sᶜ : Set (SiteVec d)) := ⟨u, fun h ↦ hu (hSB h)⟩
  exact ⟨v, hu, v, ConnectedComponent.connectedComponentMk_mem, rfl⟩

/-- The sublevel lies in the fill, which lies in the enclosing set. -/
theorem floorFill_bounds {B S : Set (Fin d → ℤ)} (hSB : S ⊆ B) :
    S ⊆ floorFill B S ∧ floorFill B S ⊆ B := by
  refine ⟨?_, ?_⟩
  · rintro u hu ⟨b, hb, v, hv, rfl⟩
    exact v.2 hu
  · intro u hu
    by_contra hb
    exact hu (floorExterior_contains hSB hb)

private theorem floorExterior_component (B S : Set (SiteVec d)) (hSB : S ⊆ B)
    (hB : ((floorGrid d).induce Bᶜ).Preconnected) {b : ↥(Bᶜ : Set (SiteVec d))} :
    floorExterior B S =
      Subtype.val '' (((floorGrid d).induce Sᶜ).connectedComponentMk
        ⟨b.1, fun hs ↦ b.2 (hSB hs)⟩).supp := by
  let f := (floorGrid d).induceHomOfLE (compl_subset_compl.2 hSB)
  change floorExterior B S = Subtype.val '' (((floorGrid d).induce Sᶜ).connectedComponentMk (f b)).supp
  ext u
  constructor
  · rintro ⟨v, hv, hu⟩
    have hc : ((floorGrid d).induce Sᶜ).connectedComponentMk v =
        ((floorGrid d).induce Sᶜ).connectedComponentMk (f b) :=
      ConnectedComponent.sound ((hB ⟨v.1, hv⟩ b).map f.toHom)
    rwa [hc] at hu
  · exact fun hu ↦ ⟨f b, b.2, hu⟩

/-- The exterior is the unique infinite component of the complement of `S`. -/
theorem floorExterior_uniqueInfinite (B S : Set (Fin d → ℤ)) (hSB : S ⊆ B)
    (hfin : B.Finite) (hinf : Bᶜ.Infinite)
    (hB : ((floorGrid d).induce Bᶜ).Preconnected) :
    ∃ C : ((floorGrid d).induce Sᶜ).ConnectedComponent,
      floorExterior B S = Subtype.val '' C.supp ∧ (Subtype.val '' C.supp).Infinite ∧
      ∀ D : ((floorGrid d).induce Sᶜ).ConnectedComponent, (Subtype.val '' D.supp).Infinite → D = C := by
  obtain ⟨u, hu⟩ := hinf.nonempty
  let b : ↥(Sᶜ : Set (SiteVec d)) := ⟨u, fun hv ↦ hu (hSB hv)⟩
  let C := ((floorGrid d).induce Sᶜ).connectedComponentMk b
  have heq : floorExterior B S = Subtype.val '' C.supp :=
    floorExterior_component B S hSB hB (b := ⟨u, hu⟩)
  refine ⟨C, heq, ?_, ?_⟩
  · rw [← heq]
    exact hinf.mono (floorExterior_contains hSB)
  · intro D hD
    have hn : ¬Subtype.val '' D.supp ⊆ B := fun h ↦ hD (hfin.subset h)
    obtain ⟨v, ⟨w, hw, rfl⟩, hv⟩ := Set.not_subset.1 hn
    have he : w.1 ∈ floorExterior B S := floorExterior_contains hSB hv
    rw [heq] at he
    obtain ⟨w', hw', heqv⟩ := he
    have heq' : w' = w := Subtype.ext heqv
    exact ConnectedComponent.eq_of_common_vertex hw (heq' ▸ hw')

/-- The exterior is preconnected whenever the complement of the enclosing set is. -/
theorem floorExterior_preconnected (B S : Set (Fin d → ℤ)) (hSB : S ⊆ B) (hne : Bᶜ.Nonempty)
    (hB : ((floorGrid d).induce Bᶜ).Preconnected) :
    ((floorGrid d).induce (floorExterior B S)).Preconnected := by
  obtain ⟨b, hb⟩ := hne
  let v : ↥(Sᶜ : Set (SiteVec d)) := ⟨b, fun h ↦ hb (hSB h)⟩
  let C := ((floorGrid d).induce Sᶜ).connectedComponentMk v
  have heq : floorExterior B S = Subtype.val '' C.supp :=
    floorExterior_component B S hSB hB (b := ⟨b, hb⟩)
  rw [heq]
  intro ⟨u, hu⟩ ⟨w, hw⟩
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨w', hw', rfl⟩ := hw
  let f : C.toSimpleGraph →g (floorGrid d).induce (Subtype.val '' C.supp) :=
    ⟨fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩, fun h ↦ h⟩
  exact (C.reachable_toSimpleGraph hu' hw').map f

private theorem floorExterior_adj {B S : Set (SiteVec d)} {u v : SiteVec d}
    (hu : u ∈ floorExterior B S) (hv : v ∉ S) (h : (floorGrid d).Adj u v) :
    v ∈ floorExterior B S := by
  obtain ⟨b, hb, u', hu', rfl⟩ := hu
  let C := ((floorGrid d).induce Sᶜ).connectedComponentMk b
  exact ⟨b, hb, ⟨v, hv⟩, C.mem_supp_of_adj_mem_supp hu' h, rfl⟩

private theorem floorFill_reaches {B S : Set (SiteVec d)} (hSB : S ⊆ B)
    {u v : SiteVec d} (p : (floorGrid d).Walk u v)
    (hu : u ∈ floorFill B S) (hv : v ∈ S) :
    ∃ w : S, ((floorGrid d).induce (floorFill B S)).Reachable
      ⟨u, hu⟩ ⟨w.1, (floorFill_bounds hSB).1 w.2⟩ := by
  classical
  induction p with
  | nil => exact ⟨⟨_, hv⟩, Reachable.refl _⟩
  | @cons u w v h p ih =>
    by_cases hus : u ∈ S
    · exact ⟨⟨u, hus⟩, Reachable.refl _⟩
    · have hwp : w ∈ floorFill B S := fun hwo ↦ hu (floorExterior_adj hwo hus h.symm)
      obtain ⟨z, hz⟩ := ih hwp hv
      have hedge : ((floorGrid d).induce (floorFill B S)).Adj ⟨u, hu⟩ ⟨w, hwp⟩ := h
      exact ⟨z, hedge.reachable.trans hz⟩

/-- Filling the finite holes of a nonempty preconnected sublevel preserves
nearest-neighbour preconnectedness. -/
theorem floorFill_preconnected {B S : Set (Fin d → ℤ)} (hSB : S ⊆ B)
    (hne : S.Nonempty) (hS : ((floorGrid d).induce S).Preconnected) :
    ((floorGrid d).induce (floorFill B S)).Preconnected := by
  obtain ⟨v, hv⟩ := hne
  intro u w
  obtain ⟨p⟩ := floorGrid_preconnected d u.1 v
  obtain ⟨q⟩ := floorGrid_preconnected d w.1 v
  obtain ⟨a, ha⟩ := floorFill_reaches hSB p u.2 hv
  obtain ⟨b, hb⟩ := floorFill_reaches hSB q w.2 hv
  exact ha.trans (((hS a b).map ((floorGrid d).induceHomOfLE
    (floorFill_bounds hSB).1).toHom).trans hb.symm)

/-- Each exterior boundary site of the fill has a neighbour in the original set. -/
theorem floorBoundary_fill_neighbor {B S : Set (Fin d → ℤ)} {w : Fin d → ℤ}
    (hw : w ∈ floorBoundary (floorFill B S)) :
    w ∉ S ∧ ∃ v ∈ S, (floorGrid d).Adj v w := by
  classical
  obtain ⟨hw, v, hv, hadj⟩ := hw
  have hwo : w ∈ floorExterior B S := Classical.not_not.1 hw
  have hws : w ∉ S := by
    obtain ⟨b, hb, u, hu, rfl⟩ := hwo
    exact u.2
  exact ⟨hws, v, Classical.byContradiction (fun hvs ↦ hv (floorExterior_adj hwo hvs hadj.symm)), hadj⟩

end LagrangianIntermittency.FloorLayer
