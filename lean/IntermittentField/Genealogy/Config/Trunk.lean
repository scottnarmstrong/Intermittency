module

public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Tree.Comb.Parent
import MatrixChaos.Tree.Comb.Paths
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Metrizable.Basic

/-! # Parent structure of the root paths of a rooted metric tree (06:70, trunk)

For a rooted metric tree `T` and a vertex `v ≠ root` let `gnsplitPar T v` be the vertex before `v` on
the path from the root. The root path of `v` is the root path of the parent followed by the edge
`s(par v, v)` (`gnsplit_path_par`). More generally the same holds for any adjacent `p v` of smaller
rank (`gnsplit_path_of_rank`). Consequently the edge product, the edge list and the height of `v`
are computed from those of `p v` (`gnsplit_edgeProduct_step`, `gnsplit_edges_step`,
`gnsplit_height_step`), and the branch height is the height of a common ancestor
(`gnsplit_branchHeight_eq`).
-/

public section

open SimpleGraph MatrixChaos

namespace IntermittentField

instance gnsplit_pseudoMetrizable {d : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

variable {m : ℕ} (T : RootedMetricTree m)

/-- The parent of `v`: the vertex before `v` on the root path (the root for the root). -/
@[expose] noncomputable def gnsplitPar (v : T.V) : T.V := (T.path v).penultimate

/-- A vertex `p v` adjacent to `v` such that the root path of `v` ends with the edge `p v – v`. -/
@[expose] def GnsplitStep (p : T.V → T.V) : Prop :=
  ∀ v, v ≠ T.root → ∃ h : T.G.Adj (p v) v, T.path v = (T.path (p v)).concat h

variable {T}

private theorem path_not_nil {v : T.V} (hv : v ≠ T.root) : ¬ (T.path v).Nil := fun h =>
  hv h.eq.symm

/-- The root path of `v` is the root path of its parent followed by one edge. -/
theorem gnsplit_step_par : GnsplitStep T (gnsplitPar T) := fun v hv => by
  have hn := path_not_nil hv
  have hd : T.path (T.path v).penultimate = (T.path v).dropLast :=
    T.path_eq_of_isPath ((T.path_isPath v).dropLast)
  refine ⟨(T.path v).adj_penultimate hn, ?_⟩
  show T.path v = (T.path (T.path v).penultimate).concat _
  rw [hd, (T.path v).concat_dropLast]

/-- Adjacent vertices have root paths that extend one another. -/
private theorem path_adj_cases {u v : T.V} (h : T.G.Adj u v) :
    T.path v = (T.path u).concat h ∨ T.path u = (T.path v).concat h.symm := by
  by_cases hu : u ∈ (T.path v).support
  · exact Or.inl (T.isTree.isAcyclic.path_concat (T.path_isPath u) (T.path_isPath v) h hu)
  · refine Or.inr (T.isTree.isAcyclic.path_concat (T.path_isPath v) (T.path_isPath u) h.symm ?_)
    exact T.isTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (T.path_isPath u)
      (T.path_isPath v) h hu

/-- A parent function with strictly decreasing rank, adjacent to every nonroot vertex, gives
the step structure. -/
theorem gnsplit_step_of_rank (p : T.V → T.V) (rk : T.V → ℕ)
    (hadj : ∀ v, v ≠ T.root → T.G.Adj (p v) v) (hrk : ∀ v, v ≠ T.root → rk (p v) < rk v) :
    GnsplitStep T p := by
  intro v
  induction hr : rk v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    intro hv
    refine ⟨hadj v hv, ?_⟩
    rcases path_adj_cases (hadj v hv) with h | h
    · exact h
    · exfalso
      by_cases hp : p v = T.root
      · have h1 := (congrArg Walk.length h).trans (Walk.length_concat _ _)
        have h0 : (T.path (p v)).length = 0 := by
          rw [hp, T.path_eq_of_isPath (Walk.IsPath.nil (G := T.G) (u := T.root))]
          rfl
        omega
      · obtain ⟨hadj', hcat⟩ := ih (rk (p v)) (hr ▸ hrk v hv) (p v) rfl hp
        have e1 : (T.path (p v)).penultimate = v := by rw [h, Walk.penultimate_concat]
        have e2 : (T.path (p v)).penultimate = p (p v) := by rw [hcat, Walk.penultimate_concat]
        have h3 := hrk v hv
        have h4 := hrk (p v) hp
        rw [← e2, e1] at h4
        omega

section Step

variable {p : T.V → T.V} (hs : GnsplitStep T p)
include hs

/-- The edge list of the root path of `v` ends with the edge to its parent. -/
theorem gnsplit_edges_step {v : T.V} (hv : v ≠ T.root) :
    (T.path v).edges = (T.path (p v)).edges ++ [s(p v, v)] := by
  obtain ⟨h, hc⟩ := hs v hv
  rw [hc, Walk.edges_concat, List.concat_eq_append]

/-- The ordered edge product at `v` is the factor of the last edge times that at the parent. -/
theorem gnsplit_edgeProduct_step {d : ℕ} (Ξ : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ) {v : T.V}
    (hv : v ≠ T.root) : T.edgeProduct Ξ v = Ξ s(p v, v) * T.edgeProduct Ξ (p v) := by
  unfold RootedMetricTree.edgeProduct
  rw [gnsplit_edges_step hs hv]
  simp

/-- The length sum along the root path of `v` (the height of `v`). -/
@[expose] noncomputable def gnsplitHt (T : RootedMetricTree m) (v : T.V) : ℝ := by
  classical exact ∑ E ∈ (T.path v).edges.toFinset, T.len E

omit hs in
theorem gnsplit_height_eq (i : Fin m) : T.height i = gnsplitHt T (T.mark i) := by
  classical
  simp only [RootedMetricTree.height, gnsplitHt]

/-- The height of `v` is the length of its last edge plus the height of its parent. -/
theorem gnsplit_ht_step {v : T.V} (hv : v ≠ T.root) :
    gnsplitHt T v = T.len s(p v, v) + gnsplitHt T (p v) := by
  classical
  have hnd : ((T.path v).edges).Nodup := (T.path_isPath v).isTrail.edges_nodup
  have h := gnsplit_edges_step hs hv
  have hn : s(p v, v) ∉ (T.path (p v)).edges := by
    rw [h] at hnd
    exact fun hm => (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
  simp only [gnsplitHt, h, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
  rw [Finset.union_comm, Finset.insert_union, Finset.empty_union, Finset.sum_insert (by simpa using hn)]

end Step

/-- The branch height is the height of a common ancestor. -/
theorem gnsplit_branchHeight_eq (i j : Fin m) {a : T.V}
    (ha : ∀ e, e ∈ (T.path a).edges ↔ e ∈ (T.path (T.mark i)).edges ∧ e ∈ (T.path (T.mark j)).edges) :
    T.branchHeight i j = gnsplitHt T a := by
  classical
  simp only [RootedMetricTree.branchHeight, gnsplitHt]
  congr 1
  ext e
  simp [ha e]

section Glue

variable {κ : Type} {k : ℕ} (T : κ → RootedMetricTree k)

/-- The vertices of the glued tree: the root `none`, the top of the trunk `some none`, and the
vertices `some (some ⟨c, v⟩)` of the class trees. -/
abbrev GnsplitV := Option (Option (Σ c, (T c).V))

/-- The vertex `v` of the class tree `T c`, in the glued tree. -/
abbrev gnsplitEmb (c : κ) (v : (T c).V) : GnsplitV T := some (some ⟨c, v⟩)

open Classical in
/-- The parent of a nonroot vertex of the glued tree: the trunk top for the root of a class tree. -/
@[expose] noncomputable def gnsplitParent : Option (Σ c, (T c).V) → GnsplitV T
  | none => none
  | some ⟨c, v⟩ => if v = (T c).root then some none else some (some ⟨c, gnsplitPar (T c) v⟩)

open Classical in
/-- A rank which decreases along `gnsplitParent`. -/
@[expose] noncomputable def gnsplitRank : GnsplitV T → ℕ
  | none => 0
  | some none => 1
  | some (some ⟨c, v⟩) => 2 + ((T c).path v).length

theorem gnsplit_length_par {c : κ} {v : (T c).V} (hv : v ≠ (T c).root) :
    ((T c).path (gnsplitPar (T c) v)).length < ((T c).path v).length := by
  obtain ⟨h, hc⟩ := gnsplit_step_par v hv
  rw [hc, Walk.length_concat]
  omega

theorem gnsplit_rank_lt (w : Option (Σ c, (T c).V)) :
    gnsplitRank T (gnsplitParent T w) < gnsplitRank T (some w) := by
  classical
  rcases w with _ | ⟨c, v⟩
  · simp [gnsplitParent, gnsplitRank]
  · by_cases hv : v = (T c).root
    · simp [gnsplitParent, gnsplitRank, hv]
      omega
    · have := gnsplit_length_par T hv
      simp [gnsplitParent, gnsplitRank, hv]
      omega

/-- The glued graph: every nonroot vertex is joined to its parent. -/
noncomputable abbrev gnsplitG : SimpleGraph (GnsplitV T) :=
  MatrixChaos.Tree.Comb.parentGraph (gnsplitParent T)
    (fun w h => (gnsplit_rank_lt T w).ne (congrArg (gnsplitRank T) h))

/-- The parent function on all vertices. -/
@[expose] noncomputable def gnsplitP : GnsplitV T → GnsplitV T
  | none => none
  | some w => gnsplitParent T w

/-- The child end of an edge: the endpoint of larger rank. -/
@[expose] noncomputable def gnsplitChild : Sym2 (GnsplitV T) → GnsplitV T :=
  Sym2.lift ⟨fun x y => by
    classical exact if gnsplitRank T x < gnsplitRank T y then y
      else if gnsplitRank T y < gnsplitRank T x then x else none, by
    intro x y
    classical
    by_cases h1 : gnsplitRank T x < gnsplitRank T y
    · simp [h1, h1.not_gt]
    · by_cases h2 : gnsplitRank T y < gnsplitRank T x <;> simp [h1, h2]⟩

theorem gnsplitChild_edge (w : Option (Σ c, (T c).V)) :
    gnsplitChild T s(gnsplitParent T w, some w) = some w := by
  classical
  have := gnsplit_rank_lt T w
  simp [gnsplitChild, this]

/-- The length of the edge from a vertex to its parent: `0` at a class root. -/
@[expose] noncomputable def gnsplitLen (ls : ℝ) : GnsplitV T → ℝ
  | none => 0
  | some none => ls
  | some (some ⟨c, v⟩) => by
    classical exact if v = (T c).root then 0 else (T c).len s(gnsplitPar (T c) v, v)

/-- The tree of 06:70: a trunk edge of length `ls` from a new root, to a new vertex, to which the
roots of the class trees are joined by edges of length `0`. -/
noncomputable abbrev gnsplitTree [Finite κ] (cl : Fin k → κ) (ls : ℝ) (hls : 0 ≤ ls) : RootedMetricTree k where
  V := GnsplitV T
  finite := by
    have : ∀ c, Finite (T c).V := fun c => (T c).finite
    infer_instance
  G := gnsplitG T
  isTree := by
    have : Finite (Option (Σ c, (T c).V)) := by
      have : ∀ c, Finite (T c).V := fun c => (T c).finite
      infer_instance
    exact MatrixChaos.Tree.Comb.parentGraph_isTree _ (gnsplitRank T) (gnsplit_rank_lt T)
  root := none
  len E := gnsplitLen T ls (gnsplitChild T E)
  len_nonneg := by
    classical
    intro E hE
    induction E using Sym2.ind with
    | h a b =>
      have key : ∀ w : Option (Σ c, (T c).V), 0 ≤ gnsplitLen T ls (some w) := by
        rintro (_ | ⟨c, v⟩)
        · exact hls
        · by_cases hv : v = (T c).root
          · simp [gnsplitLen, hv]
          · simp only [gnsplitLen, hv, ite_false]
            exact (T c).len_nonneg _ (((T c).path v).adj_penultimate (path_not_nil hv))
      have hE' : (gnsplitG T).Adj a b := hE
      change (∃ w, b = some w ∧ gnsplitParent T w = a) ∨
        (∃ w, a = some w ∧ gnsplitParent T w = b) at hE'
      rcases hE' with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
      · rw [gnsplitChild_edge]; exact key w
      · rw [Sym2.eq_swap, gnsplitChild_edge]; exact key w
  mark i := gnsplitEmb T (cl i) ((T (cl i)).mark i)

end Glue

theorem gnsplit_edgeProduct_root {d : ℕ} (Ξ : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ) :
    T.edgeProduct Ξ T.root = 1 := by
  simp [RootedMetricTree.edgeProduct,
    T.path_eq_of_isPath (Walk.IsPath.nil (G := T.G) (u := T.root))]

theorem gnsplit_ht_root : gnsplitHt T T.root = 0 := by
  classical
  simp [gnsplitHt, T.path_eq_of_isPath (Walk.IsPath.nil (G := T.G) (u := T.root))]

section GlueFacts

variable {κ : Type} [Finite κ] {k : ℕ} (T : κ → RootedMetricTree k) (cl : Fin k → κ) (ls : ℝ)
  (hls : 0 ≤ ls)

theorem gnsplit_step_glue : GnsplitStep (gnsplitTree T cl ls hls) (gnsplitP T) := by
  refine gnsplit_step_of_rank (T := gnsplitTree T cl ls hls) (gnsplitP T) (gnsplitRank T) ?_ ?_
  · rintro (_ | w) hv
    · exact absurd rfl hv
    · exact MatrixChaos.Tree.Comb.parentGraph_adj (parent := gnsplitParent T)
        (hne := fun w h => (gnsplit_rank_lt T w).ne (congrArg (gnsplitRank T) h)) w
  · rintro (_ | w) hv
    · exact absurd rfl hv
    · exact gnsplit_rank_lt T w

theorem gnsplit_ne_root (w : Option (Σ c, (T c).V)) :
    (some w : GnsplitV T) ≠ (gnsplitTree T cl ls hls).root := fun h => Option.some_ne_none _ h

omit [Finite κ] in
theorem gnsplitP_top : gnsplitP T (some none) = none := rfl

omit [Finite κ] in
theorem gnsplitP_root (c : κ) : gnsplitP T (gnsplitEmb T c (T c).root) = some none := by
  classical simp [gnsplitP, gnsplitParent]

omit [Finite κ] in
theorem gnsplitP_emb {c : κ} {v : (T c).V} (hv : v ≠ (T c).root) :
    gnsplitP T (gnsplitEmb T c v) = gnsplitEmb T c (gnsplitPar (T c) v) := by
  classical simp [gnsplitP, gnsplitParent, hv]

theorem gnsplit_len_glue (w : GnsplitV T) (hw : w ≠ none) :
    (gnsplitTree T cl ls hls).len s(gnsplitP T w, w) = gnsplitLen T ls w := by
  obtain _ | w := w
  · exact absurd rfl hw
  · exact congrArg (gnsplitLen T ls) (gnsplitChild_edge T w)

/-- The edge product of a vertex of the class tree `T c` in the glued tree: the class product
times the factor of the trunk edge, when the zero edges carry `1`. -/
theorem gnsplit_edgeProduct_glue {d : ℕ}
    (Ξ : Sym2 (gnsplitTree T cl ls hls).V → Matrix (Fin d) (Fin d) ℝ)
    (Ξc : ∀ c, Sym2 (T c).V → Matrix (Fin d) (Fin d) ℝ)
    (hΞ : ∀ c v, v ≠ (T c).root → Ξ s(gnsplitP T (gnsplitEmb T c v), gnsplitEmb T c v) =
      Ξc c s(gnsplitPar (T c) v, v))
    (hz : ∀ c, Ξ s(some none, gnsplitEmb T c (T c).root) = 1) (c : κ) (v : (T c).V) :
    (gnsplitTree T cl ls hls).edgeProduct Ξ (gnsplitEmb T c v) =
      (T c).edgeProduct (Ξc c) v * Ξ s(none, some none) := by
  have hs := gnsplit_step_glue T cl ls hls
  have hr : (gnsplitTree T cl ls hls).edgeProduct Ξ none = 1 := gnsplit_edgeProduct_root _
  induction h : ((T c).path v).length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hv : v = (T c).root
    · subst hv
      rw [gnsplit_edgeProduct_step hs Ξ (v := gnsplitEmb T c (T c).root)
          (gnsplit_ne_root T cl ls hls _), gnsplitP_root,
        gnsplit_edgeProduct_step hs Ξ (v := some none) (gnsplit_ne_root T cl ls hls none),
        gnsplitP_top, hr, hz, gnsplit_edgeProduct_root]
      simp
    · rw [gnsplit_edgeProduct_step hs Ξ (v := gnsplitEmb T c v) (gnsplit_ne_root T cl ls hls _),
        hΞ c v hv, gnsplitP_emb T hv, ih _ (h ▸ gnsplit_length_par T hv) _ rfl,
        gnsplit_edgeProduct_step gnsplit_step_par (Ξc c) hv, mul_assoc]

theorem gnsplit_ht_top : gnsplitHt (gnsplitTree T cl ls hls) (some none) = ls := by
  have hs := gnsplit_step_glue T cl ls hls
  have h0 : gnsplitHt (gnsplitTree T cl ls hls) none = 0 := gnsplit_ht_root
  have h1 := gnsplit_len_glue T cl ls hls (some none) (by simp)
  rw [gnsplitP_top] at h1
  rw [gnsplit_ht_step hs (v := some none) (gnsplit_ne_root T cl ls hls none), gnsplitP_top, h0, h1]
  simp [gnsplitLen]

/-- Heights in the glued tree: the trunk length plus the height in the class tree. -/
theorem gnsplit_ht_glue (c : κ) (v : (T c).V) :
    gnsplitHt (gnsplitTree T cl ls hls) (gnsplitEmb T c v) = ls + gnsplitHt (T c) v := by
  have hs := gnsplit_step_glue T cl ls hls
  induction h : ((T c).path v).length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rw [gnsplit_ht_step hs (v := gnsplitEmb T c v) (gnsplit_ne_root T cl ls hls _)]
    have hl := gnsplit_len_glue T cl ls hls (gnsplitEmb T c v) (by simp [gnsplitEmb])
    by_cases hv : v = (T c).root
    · subst hv
      rw [gnsplitP_root] at hl ⊢
      rw [hl, gnsplit_ht_top, gnsplit_ht_root (T := T c)]
      simp [gnsplitLen]
    · rw [gnsplitP_emb T hv] at hl ⊢
      rw [hl, ih _ (h ▸ gnsplit_length_par T hv) _ rfl, gnsplit_ht_step gnsplit_step_par hv]
      simp [gnsplitLen, hv]
      ring

end GlueFacts

end IntermittentField
