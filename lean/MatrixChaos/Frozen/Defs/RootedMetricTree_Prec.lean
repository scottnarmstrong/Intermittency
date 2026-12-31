module

public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_path

/-! # `RootedMetricTree.Prec`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:132-147`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

namespace RootedMetricTree

variable {m : ℕ} (T : RootedMetricTree m)

/-- `E ≺ v`: the edge `E` lies on the path from the root to `v` (`01-statements.tex:134`). -/
def Prec (E : Sym2 T.V) (v : T.V) : Prop := E ∈ (T.path v).edges

end RootedMetricTree

end MatrixChaos
