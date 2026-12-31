module

import MatrixChaos.Provider.RootedMetricTree_isTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.IsTreeData

/-! # `RootedMetricTree.isTreeData`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:142-146`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

/-- `01-statements.tex:142–146`: the heights and branch heights of a finite rooted metric tree satisfy
(e.tree.data). -/
theorem RootedMetricTree.isTreeData {m : ℕ} (T : RootedMetricTree m) :
    IsTreeData T.height T.branchHeight :=
  by exact MatrixChaos.Provider.RootedMetricTree.isTreeData T

end MatrixChaos
