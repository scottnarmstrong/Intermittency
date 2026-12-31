module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height

/-! # The one-vertex tree (Step 2 of Lemma 9.2, `06:70`)

The ending marks of Step 2 sit at the root of the trunk: `gnsplitPoint k` is the tree with one vertex and `k`
marks, of heights and branch heights `0`, edge products `Id` and a (vacuous) edge family on any probability
space. It serves as the class tree of all the ending marks in the trunk identity. -/

public section

open MatrixChaos MeasureTheory ProbabilityTheory
namespace IntermittentField

/-- The one-vertex tree: all `k` marks sit at the root. -/
@[expose] def gnsplitPoint (k : ℕ) : RootedMetricTree k where
  V := Unit
  finite := inferInstance
  G := ⊥
  isTree := ⟨⟨fun a b => by cases a; cases b; exact SimpleGraph.Reachable.refl _⟩, SimpleGraph.isAcyclic_bot⟩
  root := ()
  len := fun _ => 0
  len_nonneg := fun _ _ => le_rfl
  mark := fun _ => ()

theorem gnsplitPoint_edges (k : ℕ) (v : (gnsplitPoint k).V) : ((gnsplitPoint k).path v).edges = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun E hE ↦ by
    have := ((gnsplitPoint k).path v).edges_subset_edgeSet hE
    simp [gnsplitPoint] at this
    exact this

theorem gnsplitPoint_height (k : ℕ) (i : Fin k) : (gnsplitPoint k).height i = 0 := by
  simp [RootedMetricTree.height, gnsplitPoint_edges]

theorem gnsplitPoint_branchHeight (k : ℕ) (i j : Fin k) : (gnsplitPoint k).branchHeight i j = 0 := by
  simp [RootedMetricTree.branchHeight, gnsplitPoint_edges]

theorem gnsplitPoint_edgeProduct {d : ℕ} (k : ℕ) (Ξ : Sym2 (gnsplitPoint k).V → Matrix (Fin d) (Fin d) ℝ)
    (v : (gnsplitPoint k).V) : (gnsplitPoint k).edgeProduct Ξ v = 1 := by
  simp [RootedMetricTree.edgeProduct, gnsplitPoint_edges]

theorem gnsplitPoint_isEdgeFamily {d : ℕ} (k : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    (Y : NNReal → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ) (Ξ : Sym2 (gnsplitPoint k).V → Ω → Matrix (Fin d) (Fin d) ℝ) :
    IsEdgeFamily (gnsplitPoint k) P Ξ P₀ Y := by
  have hE : ∀ E : Sym2 (gnsplitPoint k).V, E ∉ (gnsplitPoint k).G.edgeSet := fun E h ↦ by
    simp [gnsplitPoint] at h
    exact h
  refine ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets _ ↦ ?_, fun E h ↦ absurd h (hE E)⟩
  have : S = ∅ := Finset.eq_empty_of_forall_notMem fun E h ↦ hE E E.2
  simp [this]

end IntermittentField
