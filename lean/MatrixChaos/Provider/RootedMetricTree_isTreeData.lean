module

public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.IsTreeData
import MatrixChaos.Tree.Comb.Paths

/-! Proof of `MatrixChaos.RootedMetricTree.isTreeData`: the height and branch height of a rooted metric tree satisfy
the tree-data axioms, with branch heights the total length of the common edges of two root paths; the ultrametric-type
inequality uses that two common ancestors of marks lie on one root path. -/

public section

namespace MatrixChaos.Provider

open Classical

theorem RootedMetricTree.isTreeData {m : ℕ} (T : RootedMetricTree m) :
    IsTreeData T.height T.branchHeight := by
  intro i j k
  let edges (v : T.V) := (T.path v).edges.toFinset
  let weight (s : Finset (Sym2 T.V)) := ∑ e ∈ s, T.len e
  have nonneg {v : T.V} {e : Sym2 T.V} (he : e ∈ edges v) : 0 ≤ T.len e :=
    T.len_nonneg _ ((T.path v).edges_subset_edgeSet (List.mem_toFinset.mp he))
  have mono {s t : Finset (Sym2 T.V)} {v : T.V} (hst : s ⊆ t) (ht : t ⊆ edges v) :
      weight s ≤ weight t :=
    Finset.sum_le_sum_of_subset_of_nonneg hst fun _ he _ => nonneg (ht he)
  change weight (edges (T.mark i) ∩ edges (T.mark i)) = weight (edges (T.mark i)) ∧
    0 ≤ weight (edges (T.mark i) ∩ edges (T.mark j)) ∧
    weight (edges (T.mark i) ∩ edges (T.mark j)) =
      weight (edges (T.mark j) ∩ edges (T.mark i)) ∧
    weight (edges (T.mark i) ∩ edges (T.mark j)) ≤
      min (weight (edges (T.mark i))) (weight (edges (T.mark j))) ∧
    min (weight (edges (T.mark i) ∩ edges (T.mark j)))
      (weight (edges (T.mark j) ∩ edges (T.mark k))) ≤ weight (edges (T.mark i) ∩ edges (T.mark k))
  refine ⟨by rw [Finset.inter_self],
    Finset.sum_nonneg fun _ he => nonneg (Finset.mem_inter.mp he).1,
    by rw [Finset.inter_comm],
    le_min (mono Finset.inter_subset_left Finset.Subset.rfl)
      (mono Finset.inter_subset_right Finset.Subset.rfl), ?_⟩
  have ancestorWeight {a u v : T.V}
      (h : ∀ e, T.Prec e a ↔ T.Prec e u ∧ T.Prec e v) :
      edges a = edges u ∩ edges v := by
    ext e
    simpa only [edges, List.mem_toFinset, Finset.mem_inter, RootedMetricTree.Prec] using h e
  obtain ⟨a, hsa, hea⟩ := T.exists_commonAncestor (T.mark i) (T.mark j)
  obtain ⟨b, hsb, heb⟩ := T.exists_commonAncestor (T.mark j) (T.mark k)
  have sub_of_ancestor {x y : T.V} (h : x ∈ (T.path y).support) : edges x ⊆ edges y := by
    intro e he
    exact List.mem_toFinset.mpr (T.prec_of_mem_support_path h (List.mem_toFinset.mp he))
  rw [← ancestorWeight hea, ← ancestorWeight heb]
  rcases le_total (T.path a).length (T.path b).length with hab | hba
  · have h := T.mem_support_path_of_length_le
      ((hsa a).mp (T.path a).end_mem_support).2 ((hsb b).mp (T.path b).end_mem_support).1 hab
    refine (min_le_left _ _).trans (mono ?_ Finset.inter_subset_left)
    exact Finset.subset_inter
      (ancestorWeight hea ▸ Finset.inter_subset_left)
      ((sub_of_ancestor h).trans (ancestorWeight heb ▸ Finset.inter_subset_right))
  · have h := T.mem_support_path_of_length_le
      ((hsb b).mp (T.path b).end_mem_support).1 ((hsa a).mp (T.path a).end_mem_support).2 hba
    refine (min_le_right _ _).trans (mono ?_ Finset.inter_subset_left)
    exact Finset.subset_inter
      ((sub_of_ancestor h).trans (ancestorWeight hea ▸ Finset.inter_subset_left))
      (ancestorWeight heb ▸ Finset.inter_subset_right)

end MatrixChaos.Provider
