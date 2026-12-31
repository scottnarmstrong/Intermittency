module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # `RootedMetricTree`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:132-147`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

/-- A finite rooted metric tree with `m` marked vertices (Definition 2.7, `01-statements.tex:134`): a finite
tree `G` on a vertex type `V`, a root, a length `len E ≥ 0` for each edge `E` (the values of `len` off the
edge set are never used), and marked vertices `mark 1, …, mark m`. -/
structure RootedMetricTree (m : ℕ) where
  /-- The vertices. -/
  V : Type
  /-- The tree is finite. -/
  finite : Finite V
  /-- The underlying graph. -/
  G : SimpleGraph V
  /-- The graph is a tree. -/
  isTree : G.IsTree
  /-- The root `o`. -/
  root : V
  /-- The edge lengths `|E|`. -/
  len : Sym2 V → ℝ
  /-- Edge lengths are nonnegative. -/
  len_nonneg : ∀ E ∈ G.edgeSet, 0 ≤ len E
  /-- The marked vertices `v_1, …, v_m`. -/
  mark : Fin m → V

end MatrixChaos
