module

public import IntermittentField.Corollaries.LLN.Star
import IntermittentField.Genealogy.Config.Trunk
import MatrixChaos.Tree.Comb.Paths

/-! # The path tree of the nested cells (Corollary 3.7(b), `06:125`)

For `lam : Fin r → ℝ` nonnegative and monotone, the rooted metric tree whose vertices are the root `none` and
`some j`, `j : Fin r`, with `some j` joined to `some (j - 1)` (to the root for `j = 0`) by an edge of
length `lam j - lam (j - 1)` (`lam (-1) := 0`) and `mark j = some j`. It has `height j = lam j`,
`branchHeight i j = lam (min i j)`, and, for the edge family `Ξ_{s(·, some j)} = X_j`, the edge product at `mark j`
is the ordered product `X_j ⋯ X_0`. -/

public section

open SimpleGraph MatrixChaos MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IntermittentField.Corollaries.Nested

variable {r : ℕ}

/-- The parent of the vertex `j`: the root for `j = 0`, else `j - 1`. -/
def pathParent (j : Fin r) : Option (Fin r) :=
  if h : (j : ℕ) = 0 then none else some ⟨j - 1, by omega⟩

/-- The increment `lam j - lam (j - 1)`, `lam (-1) := 0`, as written in the statement of `tendsto_cells_nested`. -/
@[expose] def stepLen (lam : Fin r → ℝ) (j : Fin r) : ℝ :=
  lam j - if (j : ℕ) = 0 then 0 else lam ⟨j - 1, by omega⟩

theorem pathParent_ne (j : Fin r) : pathParent j ≠ some j := by
  unfold pathParent
  split_ifs with h
  · simp
  · simp [Fin.ext_iff]; omega

@[expose] def pathRank : Option (Fin r) → ℕ
  | none => 0
  | some j => j + 1

theorem pathRank_lt (j : Fin r) : pathRank (pathParent j) < pathRank (some j) := by
  unfold pathParent
  split_ifs with h
  · simp [pathRank]
  · simp [pathRank]; omega

private theorem pathChild_edge (j : Fin r) : LLN.starChild s(pathParent j, some j) = some j := by
  unfold pathParent
  split_ifs with h
  · rfl
  · simp only [LLN.starChild, Sym2.lift_mk]
    congr 1
    refine max_eq_right (Fin.mk_le_of_le_val (by simp))

theorem stepLen_nonneg {lam : Fin r → ℝ} (h0 : ∀ i, 0 ≤ lam i) (hm : Monotone lam) (j : Fin r) :
    0 ≤ stepLen lam j := by
  unfold stepLen
  split_ifs with h
  · simpa using h0 j
  · exact sub_nonneg.2 (hm (Fin.mk_le_of_le_val (by simp)))

/-- The path tree of the marks `lam`. -/
@[expose, reducible] noncomputable def pathTree (lam : Fin r → ℝ) (h0 : ∀ i, 0 ≤ lam i) (hm : Monotone lam) :
    RootedMetricTree r where
  V := Option (Fin r)
  finite := inferInstance
  G := Tree.Comb.parentGraph pathParent pathParent_ne
  isTree := Tree.Comb.parentGraph_isTree pathParent pathRank pathRank_lt
  root := none
  len E := (LLN.starChild E).elim 0 (stepLen lam)
  len_nonneg := fun E _ ↦ by
    rcases h : LLN.starChild E with _ | j
    · simp
    · simpa using stepLen_nonneg h0 hm j
  mark j := some j

variable {lam : Fin r → ℝ} {h0 : ∀ i, 0 ≤ lam i} {hm : Monotone lam}

/-- The parent function of the path tree. -/
private def pathP : (pathTree lam h0 hm).V → (pathTree lam h0 hm).V
  | none => none
  | some j => pathParent j

private theorem pathTree_step : GnsplitStep (pathTree lam h0 hm) pathP := by
  refine gnsplit_step_of_rank (T := pathTree lam h0 hm) pathP pathRank ?_ ?_
  · rintro (_ | w) hv
    · exact absurd rfl hv
    · exact Tree.Comb.parentGraph_adj (parent := pathParent) (hne := pathParent_ne) w
  · rintro (_ | w) hv
    · exact absurd rfl hv
    · exact pathRank_lt w

private theorem pathTree_len (j : Fin r) :
    (pathTree lam h0 hm).len s(pathParent j, some j) = stepLen lam j := by
  show (LLN.starChild s(pathParent j, some j)).elim 0 (stepLen lam) = _
  rw [pathChild_edge]
  rfl


private theorem range_filter_le (n j : ℕ) :
    (List.range n).filter (fun x ↦ decide (x ≤ j)) = List.range (min n (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n ≤ j
    · rw [show min n (j + 1) = n by omega, show min (n + 1) (j + 1) = n + 1 by omega,
        List.range_succ]
      simp [h]
    · rw [show min n (j + 1) = j + 1 by omega, show min (n + 1) (j + 1) = j + 1 by omega]
      simp [h]

private theorem map_val_filter_finRange (k : Fin r) :
    ((List.finRange r).filter (· ≤ k)).map Fin.val = List.range (k + 1) := by
  have : ((List.finRange r).map Fin.val).filter (fun x ↦ decide (x ≤ (k : ℕ))) =
      ((List.finRange r).filter (· ≤ k)).map Fin.val := by
    rw [List.filter_map]
    rfl
  rw [← this, List.map_coe_finRange_eq_range, range_filter_le, min_eq_right (by omega)]

private theorem filter_finRange_succ (k k' : Fin r) (h : (k : ℕ) = k' + 1) :
    (List.finRange r).filter (· ≤ k) = (List.finRange r).filter (· ≤ k') ++ [k] := by
  apply List.map_injective_iff.2 Fin.val_injective
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [map_val_filter_finRange, map_val_filter_finRange, h, List.range_succ]

private theorem filter_finRange_zero (k : Fin r) (h : (k : ℕ) = 0) :
    (List.finRange r).filter (· ≤ k) = [k] := by
  apply List.map_injective_iff.2 Fin.val_injective
  rw [map_val_filter_finRange, h]
  simp [h]

/-- The edge from `j` to its parent. -/
private def pathEdge (j : Fin r) : Sym2 (Option (Fin r)) := s(pathParent j, some j)

private theorem pathEdge_inj {i j : Fin r} (h : pathEdge i = pathEdge j) : i = j := by
  have := congrArg LLN.starChild h
  simp only [pathEdge, pathChild_edge] at this
  exact Option.some.inj this

private theorem pathParent_eq {k : Fin r} (h : (k : ℕ) ≠ 0) :
    pathParent k = some ⟨k - 1, by omega⟩ := by simp [pathParent, h]

private theorem path_edges_mem (k : Fin r) (e : Sym2 (Option (Fin r))) :
    e ∈ ((pathTree lam h0 hm).path (some k)).edges ↔ ∃ w : Fin r, w ≤ k ∧ e = pathEdge w := by
  induction hk : (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rw [gnsplit_edges_step (pathTree_step (lam := lam) (h0 := h0) (hm := hm))
      (v := some k) (Option.some_ne_none _)]
    by_cases h : (k : ℕ) = 0
    · have hp : pathP (lam := lam) (h0 := h0) (hm := hm) (some k) = none := by simp [pathP, pathParent, h]
      rw [hp, (pathTree lam h0 hm).path_eq_of_isPath (Walk.IsPath.nil (G := (pathTree lam h0 hm).G)
        (u := (pathTree lam h0 hm).root))]
      refine ⟨fun hmem ↦ ?_, fun ⟨w, hw, he⟩ ↦ ?_⟩
      · simp only [Walk.edges_nil, List.nil_append, List.mem_singleton] at hmem
        exact ⟨k, le_rfl, by rw [hmem]; simp [pathEdge, pathParent, h]⟩
      · have : w = k := Fin.ext (by have := Fin.le_def.1 hw; omega)
        subst this
        simp [he, pathParent, h, pathEdge]
    · have hp : pathP (lam := lam) (h0 := h0) (hm := hm) (some k) = some ⟨k - 1, by omega⟩ := by
        simp [pathP, pathParent_eq h]
      rw [hp, List.mem_append, List.mem_singleton, ih (k - 1) (by omega) ⟨k - 1, by omega⟩ rfl]
      refine ⟨fun hmem ↦ ?_, fun ⟨w, hw, he⟩ ↦ ?_⟩
      · rcases hmem with ⟨w, hw, he⟩ | he
        · exact ⟨w, hw.trans (Fin.mk_le_of_le_val (by simp)), he⟩
        · exact ⟨k, le_rfl, by rw [he]; simp [pathEdge, pathParent_eq h]⟩
      · rcases (Fin.le_def.1 hw).lt_or_eq with hlt | heq
        · exact Or.inl ⟨w, Fin.mk_le_of_le_val (by simp; omega), he⟩
        · exact Or.inr (by rw [he, Fin.ext heq]; simp [pathEdge, pathParent_eq h]) 

private theorem path_ht (k : Fin r) : gnsplitHt (pathTree lam h0 hm) (some k) = lam k := by
  induction hk : (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    have hs := pathTree_step (lam := lam) (h0 := h0) (hm := hm)
    rw [gnsplit_ht_step hs (v := some k) (Option.some_ne_none _)]
    by_cases h : (k : ℕ) = 0
    · have hp : pathP (lam := lam) (h0 := h0) (hm := hm) (some k) = none := by
        simp [pathP, pathParent, h]
      rw [hp, show gnsplitHt (pathTree lam h0 hm) none = 0 from gnsplit_ht_root]
      have := pathTree_len (lam := lam) (h0 := h0) (hm := hm) k
      simp only [pathParent, h, dite_true] at this ⊢
      rw [this, stepLen]
      simp [h]
    · have hp : pathP (lam := lam) (h0 := h0) (hm := hm) (some k) = some ⟨k - 1, by omega⟩ := by
        simp [pathP, pathParent_eq h]
      rw [hp, ih (k - 1) (by omega) ⟨k - 1, by omega⟩ rfl]
      have := pathTree_len (lam := lam) (h0 := h0) (hm := hm) k
      rw [pathParent_eq h] at this
      rw [this, stepLen]
      simp [h]

/-- The height of the mark `j` is `lam j`. -/
theorem pathTree_height : (pathTree lam h0 hm).height = lam := by
  funext j
  rw [gnsplit_height_eq]
  exact path_ht j

/-- The branch height of the marks `i, j` is `lam (min i j)`. -/
theorem pathTree_branchHeight (i j : Fin r) : (pathTree lam h0 hm).branchHeight i j = lam (min i j) := by
  rw [gnsplit_branchHeight_eq (a := some (min i j)) i j, path_ht]
  intro e
  rw [path_edges_mem, path_edges_mem, path_edges_mem]
  refine ⟨fun ⟨w, hw, he⟩ ↦ ⟨⟨w, hw.trans (min_le_left _ _), he⟩, ⟨w, hw.trans (min_le_right _ _), he⟩⟩,
    fun ⟨⟨w, hw, he⟩, ⟨w', hw', he'⟩⟩ ↦ ⟨w, le_min hw ?_, he⟩⟩
  exact (pathEdge_inj (he.symm.trans he')) ▸ hw'

/-- The ordered product at the mark `k` is `X_k` times that at the mark `k - 1`. -/
theorem pathListProd_succ {d : ℕ} {Ω : Type*} (Xl : Fin r → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω)
    (k k' : Fin r) (h : (k : ℕ) = k' + 1) :
    (((List.finRange r).filter (· ≤ k)).reverse.map fun i ↦ Xl i ω).prod =
      Xl k ω * (((List.finRange r).filter (· ≤ k')).reverse.map fun i ↦ Xl i ω).prod := by
  rw [filter_finRange_succ k k' h]
  simp

/-- The edge factors: the `j`-th edge carries `Xl j`. -/
@[expose] def pathXi {d : ℕ} {Ω : Type*} (Xl : Fin r → Ω → Matrix (Fin d) (Fin d) ℝ) (i0 : Fin r)
    (E : Sym2 (Option (Fin r))) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Xl ((LLN.starChild E).getD i0) ω

/-- The edge product at the mark `j` is `X_j ⋯ X_0`. -/
theorem pathTree_edgeProduct {d : ℕ} {Ω : Type*} (Xl : Fin r → Ω → Matrix (Fin d) (Fin d) ℝ)
    (i0 : Fin r) (ω : Ω) (k : Fin r) :
    (pathTree lam h0 hm).edgeProduct (fun E ↦ pathXi Xl i0 E ω) (some k) =
      (((List.finRange r).filter (· ≤ k)).reverse.map fun i ↦ Xl i ω).prod := by
  induction hk : (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    have hs := pathTree_step (lam := lam) (h0 := h0) (hm := hm)
    rw [gnsplit_edgeProduct_step hs _ (v := some k) (Option.some_ne_none _)]
    by_cases h : (k : ℕ) = 0
    · have hp : pathP (lam := lam) (h0 := h0) (hm := hm) (some k) = none := by
        simp [pathP, pathParent, h]
      rw [hp, show (pathTree lam h0 hm).edgeProduct _ none = 1 from gnsplit_edgeProduct_root _,
        filter_finRange_zero k h]
      simp only [pathXi, LLN.starChild, Sym2.lift_mk]
      simp
    · have hp : pathP (lam := lam) (h0 := h0) (hm := hm) (some k) = some ⟨k - 1, by omega⟩ := by
        simp [pathP, pathParent_eq h]
      rw [hp, ih (k - 1) (by omega) ⟨k - 1, by omega⟩ rfl,
        filter_finRange_succ k ⟨k - 1, by omega⟩ (by simp; omega)]
      have : pathXi Xl i0 s(some (⟨k - 1, by omega⟩ : Fin r), some k) ω = Xl k ω := by
        simp only [pathXi, LLN.starChild, Sym2.lift_mk]
        simp only [Option.getD_some]
        rw [max_eq_right (Fin.mk_le_of_le_val (by simp))]
      rw [this]
      simp

/-- The edge factors `Xl j` form an edge family of the path tree. -/
theorem pathTree_isEdgeFamily {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Xl : Fin r → Ω → Matrix (Fin d) (Fin d) ℝ) (i0 : Fin r) (hind : iIndepFun Xl P)
    (hlaw : ∀ j, IdentDistrib (Xl j) (brownianSL hG₀ (stepLen lam j).toNNReal) P P₀) :
    IsEdgeFamily (pathTree lam h0 hm) P (fun E ω ↦ pathXi Xl i0 E ω) P₀ (brownianSL hG₀) := by
  have hc : ∀ {E}, E ∈ (pathTree lam h0 hm).G.edgeSet → ∃ w, E = pathEdge w ∧
      LLN.starChild E = some w := fun {E} hE ↦ by
    obtain ⟨w, rfl⟩ := LLN.lln_exists_parent_edge (parent := pathParent) (hne := pathParent_ne) hE
    exact ⟨w, rfl, pathChild_edge w⟩
  refine ⟨?_, fun E hE ↦ ?_⟩
  · have hinj : Function.Injective
        fun E : (pathTree lam h0 hm).G.edgeSet ↦ ((LLN.starChild E.1).getD i0) := by
      intro E F h
      obtain ⟨w, hw, hcw⟩ := hc E.2
      obtain ⟨w', hw', hcw'⟩ := hc F.2
      simp only [hcw, hcw', Option.getD_some] at h
      exact Subtype.ext (hw.trans ((congrArg pathEdge h).trans hw'.symm))
    exact hind.precomp hinj
  · obtain ⟨w, hw, hcw⟩ := hc hE
    have hl : (pathTree lam h0 hm).len E = stepLen lam w := by rw [hw]; exact pathTree_len w
    rw [hl]
    have : (fun ω ↦ pathXi Xl i0 E ω) = Xl w := by
      funext ω; simp [pathXi, hcw]
    rw [this]
    exact hlaw w

end IntermittentField.Corollaries.Nested
