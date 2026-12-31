module

public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_path

/-! # `RootedMetricTree.height`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:132-147`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

namespace RootedMetricTree

variable {m : ℕ} (T : RootedMetricTree m)

open Classical in
/-- The height `λ_i := ∑_{E ≺ v_i} |E|` (e.tree.heights). -/
noncomputable def height (i : Fin m) : ℝ :=
  ∑ E ∈ (T.path (T.mark i)).edges.toFinset, T.len E

end RootedMetricTree

end MatrixChaos
