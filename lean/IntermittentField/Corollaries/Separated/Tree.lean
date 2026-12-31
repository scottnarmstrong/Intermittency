module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Tree.Comb.Parent
public import IntermittentField.Corollaries.LLN.Star
import IntermittentField.Genealogy.Config.Trunk
import MatrixChaos.Tree.Comb.Paths

/-! # The marked tree of the separated cells (Corollary 3.7(c), `06:127`)

The rooted metric tree with vertices `none` (the root), `some 0`, `some 1`, `some 2`, with `some 0`
joined to the root by an edge of length `l₁`, and `some 1`, `some 2` joined to `some 0` by edges of length
`l₂ - l₁`; `mark j = some j`. Its heights are `(l₁, l₂, l₂)`, its branch heights `l₁` off the diagonal, and
for the edge family `Ξ_{s(·, some j)} = X_j` the edge products at the marks are `X₀`, `X₁X₀`, `X₂X₀`. -/

public section

open SimpleGraph MatrixChaos MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IntermittentField.Corollaries.Separated

/-- The parent of the vertex `j` of the separated tree: the root for `j = 0`, else `some 0`. -/
@[expose] def sepParent (j : Fin 3) : Option (Fin 3) := if j = 0 then none else some 0

/-- The rank of a vertex (the depth). -/
@[expose] def sepRank : Option (Fin 3) → ℕ
  | none => 0
  | some j => if j = 0 then 1 else 2

/-- The length of the edge above the vertex `j`. -/
@[expose] def sepLen (l₁ l₂ : ℝ) (j : Fin 3) : ℝ := if j = 0 then l₁ else l₂ - l₁

theorem sepParent_ne (j : Fin 3) : sepParent j ≠ some j := by
  revert j; decide

theorem sepRank_lt (j : Fin 3) : sepRank (sepParent j) < sepRank (some j) := by
  revert j; decide

theorem sepChild_edge (j : Fin 3) : LLN.starChild s(sepParent j, some j) = some j := by
  revert j; decide

/-- The separated tree. -/
@[expose, reducible] noncomputable def sepTree (l₁ l₂ : ℝ) (h : 0 ≤ l₁ ∧ l₁ ≤ l₂) :
    RootedMetricTree 3 where
  V := Option (Fin 3)
  finite := inferInstance
  G := Tree.Comb.parentGraph sepParent sepParent_ne
  isTree := Tree.Comb.parentGraph_isTree sepParent sepRank sepRank_lt
  root := none
  len E := (LLN.starChild E).elim 0 (sepLen l₁ l₂)
  len_nonneg := fun E _ ↦ by
    rcases hc : LLN.starChild E with _ | j
    · simp
    · simp only [Option.elim_some, sepLen]
      split_ifs <;> linarith [h.1, h.2]
  mark j := some j

variable {l₁ l₂ : ℝ} {h : 0 ≤ l₁ ∧ l₁ ≤ l₂}

private def sepP : (sepTree l₁ l₂ h).V → (sepTree l₁ l₂ h).V
  | none => none
  | some j => sepParent j

private theorem sepTree_step : GnsplitStep (sepTree l₁ l₂ h) (sepP (h := h)) := by
  refine gnsplit_step_of_rank (T := sepTree l₁ l₂ h) sepP sepRank ?_ ?_
  · rintro (_ | w) hv
    · exact absurd rfl hv
    · exact Tree.Comb.parentGraph_adj (parent := sepParent) (hne := sepParent_ne) w
  · rintro (_ | w) hv
    · exact absurd rfl hv
    · exact sepRank_lt w

/-- The length of the edge above `j`. -/
theorem sepTree_len (j : Fin 3) :
    (sepTree l₁ l₂ h).len s(sepParent j, some j) = sepLen l₁ l₂ j := by
  show (LLN.starChild s(sepParent j, some j)).elim 0 (sepLen l₁ l₂) = _
  rw [sepChild_edge]
  rfl

private theorem len_zero : (sepTree l₁ l₂ h).len s(none, some 0) = l₁ := by
  have := sepTree_len (l₁ := l₁) (l₂ := l₂) (h := h) 0
  rw [show sepParent 0 = none by simp [sepParent]] at this
  rw [this]
  simp [sepLen]

private theorem len_succ (j : Fin 3) (hj : j ≠ 0) :
    (sepTree l₁ l₂ h).len s(some 0, some j) = l₂ - l₁ := by
  have := sepTree_len (l₁ := l₁) (l₂ := l₂) (h := h) j
  rw [show sepParent j = some 0 by simp [sepParent, hj]] at this
  rw [this]
  simp [sepLen, hj]

private theorem path_root : (sepTree l₁ l₂ h).path none = Walk.nil :=
  (sepTree l₁ l₂ h).path_eq_of_isPath (Walk.IsPath.nil (G := (sepTree l₁ l₂ h).G)
    (u := (sepTree l₁ l₂ h).root))

theorem sepTree_edges_zero : ((sepTree l₁ l₂ h).path (some 0)).edges = [s(none, some 0)] := by
  rw [gnsplit_edges_step (sepTree_step (h := h)) (v := some 0) (Option.some_ne_none _)]
  have hp : sepP (h := h) (some 0) = none := by simp [sepP, sepParent]
  rw [hp, path_root]
  simp

theorem sepTree_edges_succ (j : Fin 3) (hj : j ≠ 0) :
    ((sepTree l₁ l₂ h).path (some j)).edges = [s(none, some 0), s(some 0, some j)] := by
  rw [gnsplit_edges_step (sepTree_step (h := h)) (v := some j) (Option.some_ne_none _)]
  have : sepP (h := h) (some j) = some 0 := by simp [sepP, sepParent, hj]
  rw [this, sepTree_edges_zero]
  rfl

private theorem ht_zero : gnsplitHt (sepTree l₁ l₂ h) (some 0) = l₁ := by
  rw [gnsplit_ht_step (sepTree_step (h := h)) (v := some 0) (Option.some_ne_none _)]
  have hp : sepP (h := h) (some 0) = none := by simp [sepP, sepParent]
  rw [hp, show gnsplitHt (sepTree l₁ l₂ h) none = 0 from gnsplit_ht_root, len_zero, add_zero]

private theorem ht_succ (j : Fin 3) (hj : j ≠ 0) : gnsplitHt (sepTree l₁ l₂ h) (some j) = l₂ := by
  rw [gnsplit_ht_step (sepTree_step (h := h)) (v := some j) (Option.some_ne_none _)]
  have hp : sepP (h := h) (some j) = some 0 := by simp [sepP, sepParent, hj]
  rw [hp, ht_zero, len_succ j hj]
  ring

/-- The heights of the marks are `(l₁, l₂, l₂)`. -/
theorem sepTree_height : (sepTree l₁ l₂ h).height = ![l₁, l₂, l₂] := by
  funext j
  rw [gnsplit_height_eq]
  fin_cases j
  · exact ht_zero
  · exact ht_succ 1 (by decide)
  · exact ht_succ 2 (by decide)

/-- The branch height of two distinct marks is `l₁`, that of a mark with itself its height. -/
theorem sepTree_branchHeight (i j : Fin 3) :
    (sepTree l₁ l₂ h).branchHeight i j = if i = j then ![l₁, l₂, l₂] i else l₁ := by
  by_cases hij : i = j
  · subst hij
    rw [gnsplit_branchHeight_eq (a := some i) i i (fun e ↦ and_self_iff.symm)]
    have := congrFun (sepTree_height (h := h)) i
    rw [gnsplit_height_eq] at this
    simp only [↓reduceIte]
    exact this
  · simp only [hij, ↓reduceIte]
    rw [gnsplit_branchHeight_eq (a := some 0) i j, ht_zero]
    intro e
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · exact absurd rfl hij
    · show _ ↔ e ∈ ((sepTree l₁ l₂ h).path (some 0)).edges ∧ e ∈ ((sepTree l₁ l₂ h).path (some j)).edges
      rw [sepTree_edges_zero, sepTree_edges_succ j hj]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · show _ ↔ e ∈ ((sepTree l₁ l₂ h).path (some i)).edges ∧ e ∈ ((sepTree l₁ l₂ h).path (some 0)).edges
      rw [sepTree_edges_zero, sepTree_edges_succ i hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · have hne : s(some (0 : Fin 3), some i) ≠ s(some 0, some j) := fun hh ↦ by
        rcases Sym2.eq_iff.1 hh with ⟨-, h2⟩ | ⟨h1, h2⟩
        · exact hij (Option.some.inj h2)
        · exact hij ((Option.some.inj h2).trans (Option.some.inj h1))
      show _ ↔ e ∈ ((sepTree l₁ l₂ h).path (some i)).edges ∧ e ∈ ((sepTree l₁ l₂ h).path (some j)).edges
      rw [sepTree_edges_zero, sepTree_edges_succ i hi, sepTree_edges_succ j hj]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl; simp
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact absurd (h1.symm.trans h2) hne

/-- The factor of the edge above `j`. -/
@[expose] def sepIdx (E : Sym2 (Option (Fin 3))) : Fin 3 := (LLN.starChild E).getD 0

/-- The edge product at the mark `0`, `1`, `2`. -/
theorem sepTree_edgeProduct {d : ℕ} {Ω : Type*} (Xl : Fin 3 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ω : Ω) (j : Fin 3) :
    (sepTree l₁ l₂ h).edgeProduct (fun E ↦ Xl (sepIdx E) ω) (some j) =
      if j = 0 then Xl 0 ω else Xl j ω * Xl 0 ω := by
  have hs := sepTree_step (h := h)
  rw [gnsplit_edgeProduct_step hs _ (v := some j) (Option.some_ne_none _)]
  by_cases hj : j = 0
  · subst hj
    have hp : sepP (h := h) (some 0) = none := by simp [sepP, sepParent]
    rw [hp, show (sepTree l₁ l₂ h).edgeProduct _ none = 1 from gnsplit_edgeProduct_root _]
    simp [sepIdx, LLN.starChild]
  · have hp : sepP (h := h) (some j) = some 0 := by simp [sepP, sepParent, hj]
    rw [hp, gnsplit_edgeProduct_step hs _ (v := some 0) (Option.some_ne_none _)]
    have hp0 : sepP (h := h) (some 0) = none := by simp [sepP, sepParent]
    rw [hp0, show (sepTree l₁ l₂ h).edgeProduct _ none = 1 from gnsplit_edgeProduct_root _]
    have h1 : sepIdx s(some (0 : Fin 3), some j) = j := by
      have : ∀ j : Fin 3, sepIdx s(some (0 : Fin 3), some j) = j := by decide
      exact this j
    have h0 : sepIdx s(none, some (0 : Fin 3)) = 0 := rfl
    simp [h1, h0, hj]

/-- The edges of the separated tree are the edges above its three vertices `some j`. -/
theorem sepTree_edgeSet :
    (sepTree l₁ l₂ h).G.edgeSet = Set.range fun j : Fin 3 ↦ s(sepParent j, some j) := by
  refine Set.Subset.antisymm (fun E hE ↦ ?_) (Set.range_subset_iff.2 fun w ↦
    Tree.Comb.parentGraph_adj (parent := sepParent) (hne := sepParent_ne) w)
  obtain ⟨w, hw⟩ := LLN.lln_exists_parent_edge (parent := sepParent) (hne := sepParent_ne) hE
  exact ⟨w, hw.symm⟩

/-- The factors `X_j` form an edge family of the separated tree. -/
theorem sepTree_isEdgeFamily {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Xl : Fin 3 → Ω → Matrix (Fin d) (Fin d) ℝ) (hind : iIndepFun Xl P)
    (h0 : IdentDistrib (Xl 0) (brownianSL hG₀ l₁.toNNReal) P P₀)
    (h1 : IdentDistrib (Xl 1) (brownianSL hG₀ (l₂ - l₁).toNNReal) P P₀)
    (h2 : IdentDistrib (Xl 2) (brownianSL hG₀ (l₂ - l₁).toNNReal) P P₀) :
    IsEdgeFamily (sepTree l₁ l₂ h) P (fun E ω ↦ Xl (sepIdx E) ω) P₀ (brownianSL hG₀) := by
  have hc : ∀ {E}, E ∈ (sepTree l₁ l₂ h).G.edgeSet →
      ∃ w, E = s(sepParent w, some w) ∧ sepIdx E = w := fun {E} hE ↦ by
    rw [sepTree_edgeSet] at hE
    obtain ⟨w, rfl⟩ := hE
    exact ⟨w, rfl, by simp [sepIdx, sepChild_edge]⟩
  refine ⟨?_, fun E hE ↦ ?_⟩
  · have hinj : Function.Injective fun E : (sepTree l₁ l₂ h).G.edgeSet ↦ sepIdx E.1 := by
      intro E F hEF
      obtain ⟨w, hw, hcw⟩ := hc E.2
      obtain ⟨w', hw', hcw'⟩ := hc F.2
      simp only at hEF
      rw [hcw, hcw'] at hEF
      exact Subtype.ext (hw.trans ((congrArg (fun w ↦ s(sepParent w, some w)) hEF).trans hw'.symm))
    exact hind.precomp hinj
  · obtain ⟨w, hw, hcw⟩ := hc hE
    have hl : (sepTree l₁ l₂ h).len E = sepLen l₁ l₂ w := by rw [hw]; exact sepTree_len w
    rw [hl]
    have : (fun ω ↦ Xl (sepIdx E) ω) = Xl w := by funext ω; rw [hcw]
    rw [this]
    fin_cases w
    · simpa [sepLen] using h0
    · simpa [sepLen] using h1
    · simpa [sepLen] using h2

end IntermittentField.Corollaries.Separated
