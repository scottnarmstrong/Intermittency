module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Tree.Comb.Parent
import IntermittentField.Genealogy.Config.Trunk
import MatrixChaos.Tree.Comb.Paths

/-! # The star tree (Corollary 3.12(a), `06:154`)

The rooted metric tree with the root `none` and the vertices `some j` (`j : Fin r`), each joined to the
root by an edge of length `lam j`; `mark j = some j`. Its heights are `lam`, its branch heights `lam j`
on the diagonal and `0` off it, and for the edge family `Ξ_{s(none, some j)} = X_j` the edge product at the
mark `j` is `X_j`. -/

public section

open SimpleGraph MatrixChaos MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IntermittentField.Corollaries.LLN

variable {r : ℕ}

/-- The parent of every vertex of the star is the root. -/
@[expose] def starParent (_ : Fin r) : Option (Fin r) := none

/-- The rank of a vertex (the depth). -/
@[expose] def starRank : Option (Fin r) → ℕ
  | none => 0
  | some _ => 1

theorem starParent_ne (j : Fin r) : starParent j ≠ some j := by simp [starParent]

theorem starRank_lt (j : Fin r) : starRank (starParent j) < starRank (some j) := by
  simp [starParent, starRank]

/-- The child endpoint of an edge. -/
@[expose] def starChild : Sym2 (Option (Fin r)) → Option (Fin r) :=
  Sym2.lift ⟨fun a b ↦ match a, b with
    | some x, some y => some (max x y)
    | some x, none => some x
    | none, some y => some y
    | none, none => none, fun a b ↦ by cases a <;> cases b <;> simp [max_comm]⟩

theorem starChild_edge (j : Fin r) : starChild s(starParent j, some j) = some j := rfl

/-- The star tree with edge lengths `lam`. -/
@[expose, reducible] noncomputable def starTree (lam : Fin r → ℝ) (h : ∀ j, 0 ≤ lam j) :
    RootedMetricTree r where
  V := Option (Fin r)
  finite := inferInstance
  G := Tree.Comb.parentGraph starParent starParent_ne
  isTree := Tree.Comb.parentGraph_isTree starParent starRank starRank_lt
  root := none
  len E := (starChild E).elim 0 lam
  len_nonneg := fun E _ ↦ by
    rcases hc : starChild E with _ | j
    · simp
    · exact h j
  mark j := some j

variable {lam : Fin r → ℝ} {h : ∀ j, 0 ≤ lam j}

private def starP : (starTree lam h).V → (starTree lam h).V := fun _ ↦ none

private theorem starTree_step : GnsplitStep (starTree lam h) (starP (h := h)) :=
  gnsplit_step_of_rank (T := starTree lam h) starP starRank
    (fun v hv ↦ by
      rcases v with _ | w
      · exact absurd rfl hv
      · exact Tree.Comb.parentGraph_adj (parent := starParent) (hne := starParent_ne) w)
    (fun v hv ↦ by
      rcases v with _ | w
      · exact absurd rfl hv
      · exact starRank_lt w)

private theorem starTree_len (j : Fin r) : (starTree lam h).len s(starParent j, some j) = lam j := by
  show (starChild s(starParent j, some j)).elim 0 lam = _
  rw [starChild_edge]
  rfl

private theorem edges_some (j : Fin r) :
    ((starTree lam h).path (some j)).edges = [s(none, some j)] := by
  rw [gnsplit_edges_step (starTree_step (h := h)) (v := some j) (Option.some_ne_none _)]
  show ((starTree lam h).path (starTree lam h).root).edges ++ _ = _
  rw [(starTree lam h).path_eq_of_isPath (Walk.IsPath.nil (G := (starTree lam h).G)
    (u := (starTree lam h).root))]
  rfl

private theorem ht_some (j : Fin r) : gnsplitHt (starTree lam h) (some j) = lam j := by
  rw [gnsplit_ht_step (starTree_step (h := h)) (v := some j) (Option.some_ne_none _),
    show gnsplitHt (starTree lam h) (starP (some j)) = 0 from gnsplit_ht_root]
  exact (add_zero _).trans (starTree_len j)

/-- The heights of the marks are `lam`. -/
theorem starTree_height : (starTree lam h).height = lam := by
  funext j
  rw [gnsplit_height_eq]
  exact ht_some j

/-- The branch height of two distinct marks is `0`, that of a mark with itself its height. -/
theorem starTree_branchHeight (i j : Fin r) :
    (starTree lam h).branchHeight i j = if i = j then lam i else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl,
      gnsplit_branchHeight_eq (a := some i) i i (fun e ↦ and_self_iff.symm)]
    exact ht_some i
  · have ha : ∀ e, e ∈ ((starTree lam h).path none).edges ↔
        e ∈ ((starTree lam h).path ((starTree lam h).mark i)).edges ∧
          e ∈ ((starTree lam h).path ((starTree lam h).mark j)).edges := by
      intro e
      rw [(starTree lam h).path_eq_of_isPath (Walk.IsPath.nil (G := (starTree lam h).G)
        (u := (starTree lam h).root))]
      change e ∈ ([] : List _) ↔ e ∈ ((starTree lam h).path (some i)).edges ∧
        e ∈ ((starTree lam h).path (some j)).edges
      rw [edges_some, edges_some]
      simp only [List.not_mem_nil, false_iff, List.mem_singleton, not_and]
      rintro rfl h2
      exact hij (by simpa using h2)
    rw [ite_eq_right hij, gnsplit_branchHeight_eq i j ha]
    exact gnsplit_ht_root

/-- The factor of the edge above `j`. -/
@[expose] def starIdx [NeZero r] (E : Sym2 (Option (Fin r))) : Fin r := (starChild E).getD 0

/-- The edge product at the mark `j` is the factor `X_j`. -/
theorem starTree_edgeProduct [NeZero r] {d : ℕ} {Ω : Type*}
    (Xl : Fin r → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) (j : Fin r) :
    (starTree lam h).edgeProduct (fun E ↦ Xl (starIdx E) ω) (some j) = Xl j ω := by
  rw [gnsplit_edgeProduct_step (starTree_step (h := h)) _ (v := some j) (Option.some_ne_none _),
    show (starTree lam h).edgeProduct _ (starP (some j)) = 1 from gnsplit_edgeProduct_root _,
    mul_one]
  rfl

/-- Every edge of a parent graph joins a vertex to its parent. -/
theorem lln_exists_parent_edge {W : Type} {parent : W → Option W} {hne : ∀ w, parent w ≠ some w}
    {E : Sym2 (Option W)} (hE : E ∈ (Tree.Comb.parentGraph parent hne).edgeSet) :
    ∃ w : W, E = s(parent w, some w) := by
  induction E using Sym2.ind with
  | _ a b =>
    rcases hE with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
    · exact ⟨w, rfl⟩
    · exact ⟨w, Sym2.eq_swap⟩

/-- The independent factors `X_j` form an edge family of the star. -/
theorem starTree_isEdgeFamily [NeZero r] {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Xl : Fin r → Ω → Matrix (Fin d) (Fin d) ℝ) (hind : iIndepFun Xl P)
    (hlaw : ∀ j, IdentDistrib (Xl j) (brownianSL hG₀ (lam j).toNNReal) P P₀) :
    IsEdgeFamily (starTree lam h) P (fun E ω ↦ Xl (starIdx E) ω) P₀ (brownianSL hG₀) := by
  have hc : ∀ {E}, E ∈ (starTree lam h).G.edgeSet →
      ∃ w, E = s(starParent w, some w) ∧ starIdx E = w := fun {E} hE ↦ by
    obtain ⟨w, rfl⟩ := lln_exists_parent_edge (parent := starParent) (hne := starParent_ne) hE
    exact ⟨w, rfl, rfl⟩
  refine ⟨?_, fun E hE ↦ ?_⟩
  · have hinj : Function.Injective fun E : (starTree lam h).G.edgeSet ↦ starIdx E.1 := by
      intro E F hEF
      obtain ⟨w, hw, hcw⟩ := hc E.2
      obtain ⟨w', hw', hcw'⟩ := hc F.2
      simp only at hEF
      rw [hcw, hcw'] at hEF
      exact Subtype.ext (hw.trans ((congrArg (fun w ↦ s(starParent w, some w)) hEF).trans hw'.symm))
    exact hind.precomp hinj
  · obtain ⟨w, hw, hcw⟩ := hc hE
    have hl : (starTree lam h).len E = lam w := by rw [hw]; exact starTree_len w
    rw [hl]
    have : (fun ω ↦ Xl (starIdx E) ω) = Xl w := by funext ω; rw [hcw]
    rw [this]
    exact hlaw w

end IntermittentField.Corollaries.LLN
