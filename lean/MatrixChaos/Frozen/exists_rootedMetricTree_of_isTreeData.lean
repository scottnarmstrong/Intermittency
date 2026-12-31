module

import MatrixChaos.Provider.exists_rootedMetricTree_of_isTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.IsTreeData

/-! # `exists_rootedMetricTree_of_isTreeData`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:147`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

/-- `01-statements.tex:147`: any numbers which satisfy (e.tree.data) are the heights and branch
heights of the marked vertices of a finite rooted metric tree. -/
theorem exists_rootedMetricTree_of_isTreeData {m : ℕ} {lam : Fin m → ℝ}
    {lam₂ : Fin m → Fin m → ℝ} (h : IsTreeData lam lam₂) :
    ∃ T : RootedMetricTree m, T.height = lam ∧ T.branchHeight = lam₂ :=
  by exact MatrixChaos.Provider.exists_rootedMetricTree_of_isTreeData h

end MatrixChaos
