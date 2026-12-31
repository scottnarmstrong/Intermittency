module

public import MatrixChaos.Frozen.Defs.RootedMetricTree

/-! # `RootedMetricTree.path`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:132-147`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

namespace RootedMetricTree

variable {m : ℕ} (T : RootedMetricTree m)

/-- The path from the root to `v`, chosen from the proved uniqueness statement
`SimpleGraph.IsTree.existsUnique_path`. -/
noncomputable def path (v : T.V) : T.G.Walk T.root v :=
  (T.isTree.existsUnique_path T.root v).exists.choose

end RootedMetricTree

end MatrixChaos
