module

public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import Mathlib.Basic.NNReal.Basic
import MatrixChaos.Tree.Comb.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Clocks along ordered paths

Each edge clock starts at the sum of the preceding lengths and stops when the edge ends.
Two paths from the root share the clocks along their common initial segment.
-/

public section

open scoped NNReal

namespace MatrixChaos.Tree

variable {E : Type*}

/-- Total length of a sequence of edges with nonnegative lengths. -/
@[expose] def pathLength (len : E → ℝ≥0) (es : List E) : ℝ≥0 := (es.map len).sum

/-- Edges paired with their start times, in path order. -/
@[expose] def timedEdges (len : E → ℝ≥0) (a : ℝ≥0) : List E → List (E × ℝ≥0)
  | [] => []
  | e :: es => (e, a) :: timedEdges len (a + len e) es

/-- The portion of an edge traversed at a given absolute time. -/
@[expose] def edgeClock (len : E → ℝ≥0) (p : E × ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  min (len p.1) (t - p.2)

@[simp] theorem pathLength_nil (len : E → ℝ≥0) : pathLength len [] = 0 := rfl

@[simp] theorem pathLength_cons (len : E → ℝ≥0) (e : E) (es : List E) :
    pathLength len (e :: es) = len e + pathLength len es := rfl

theorem edgeClock_min (len : E → ℝ≥0) (p : E × ℝ≥0) (s t : ℝ≥0) :
    min (edgeClock len p s) (edgeClock len p t) = edgeClock len p (min s t) := by
  have hm : Monotone (edgeClock len p) := fun _ _ h =>
    min_le_min_left _ (tsub_le_tsub_right h _)
  rcases le_total s t with h | h
  · rw [min_eq_left h, min_eq_left (hm h)]
  · rw [min_eq_right h, min_eq_right (hm h)]

theorem sum_edgeClock (len : E → ℝ≥0) (a t : ℝ≥0) (es : List E) :
    ((timedEdges len a es).map fun p => edgeClock len p t).sum =
      min (pathLength len es) (t - a) := by
  induction es generalizing a with
  | nil => simp [timedEdges]
  | cons e es ih =>
    simp only [timedEdges, List.map_cons, List.sum_cons, ih, pathLength_cons]
    rw [edgeClock, ← tsub_tsub]
    by_cases h : t - a ≤ len e
    · rw [min_eq_right h, tsub_eq_zero_of_le h, min_zero, add_zero,
        min_eq_right (h.trans le_self_add)]
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [min_eq_left h', add_min, add_tsub_cancel_of_le h']

variable {m : ℕ} (T : RootedMetricTree m)

open Classical in
private theorem pathLength_path (v : T.V) :
    (pathLength (fun E => (T.len E).toNNReal) (T.path v).edges : ℝ) =
      ∑ E ∈ (T.path v).edges.toFinset, T.len E := by
  classical
  unfold pathLength
  rw [← List.sum_toFinset _ (T.path_isPath v).edges_nodup, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun E hE => Real.coe_toNNReal _
    (T.len_nonneg E ((T.path v).edges_subset_edgeSet (List.mem_toFinset.mp hE)))

theorem pathLength_height (i : Fin m) :
    (pathLength (fun E => (T.len E).toNNReal) (T.path (T.mark i)).edges : ℝ) = T.height i :=
  pathLength_path T (T.mark i)

/-- The marked paths split into an identical prefix and edge-disjoint suffixes. -/
theorem exists_branchSplit (i j : Fin m) :
    ∃ cs xs ys : List (Sym2 T.V),
      (T.path (T.mark i)).edges = cs ++ xs ∧ (T.path (T.mark j)).edges = cs ++ ys ∧
      cs.Nodup ∧ cs.Disjoint xs ∧ cs.Disjoint ys ∧ xs.Disjoint ys ∧
      (pathLength (fun E => (T.len E).toNNReal) cs : ℝ) = T.branchHeight i j := by
  classical
  obtain ⟨v, hv, he⟩ := T.exists_commonAncestor (T.mark i) (T.mark j)
  have hi := (hv v).mp (T.path v).end_mem_support
  let cs := (T.path v).edges
  let xs := ((T.path (T.mark i)).dropUntil v hi.1).edges
  let ys := ((T.path (T.mark j)).dropUntil v hi.2).edges
  have hx : (T.path (T.mark i)).edges = cs ++ xs := by
    dsimp [cs, xs]
    rw [T.path_eq_takeUntil hi.1, ← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have hy : (T.path (T.mark j)).edges = cs ++ ys := by
    dsimp [cs, ys]
    rw [T.path_eq_takeUntil hi.2, ← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have hcx := List.disjoint_of_nodup_append (hx ▸ (T.path_isPath (T.mark i)).edges_nodup)
  have hcy := List.disjoint_of_nodup_append (hy ▸ (T.path_isPath (T.mark j)).edges_nodup)
  refine ⟨cs, xs, ys, hx, hy, (T.path_isPath v).edges_nodup, hcx, hcy, ?_, ?_⟩
  · intro E hE hE'
    apply hcx ((he E).mpr ?_) hE
    change E ∈ (T.path (T.mark i)).edges ∧ E ∈ (T.path (T.mark j)).edges
    rw [hx, hy]
    exact ⟨List.mem_append_right cs hE, List.mem_append_right cs hE'⟩
  · rw [pathLength_path, RootedMetricTree.branchHeight]
    congr 1
    ext E
    simpa only [cs, Finset.mem_inter, List.mem_toFinset, RootedMetricTree.Prec] using he E

end MatrixChaos.Tree
