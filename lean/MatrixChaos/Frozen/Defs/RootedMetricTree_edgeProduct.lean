module

public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_path

/-! # `RootedMetricTree.edgeProduct`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:132-147`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

namespace RootedMetricTree

variable {m : ℕ} (T : RootedMetricTree m)

/-- The ordered product `Ξ^𝒯(v) := Ξ_{E_r} ⋯ Ξ_{E_2} Ξ_{E_1}` along the path `E_1, …, E_r` from
the root to `v`, the edge nearest to `v` on the left; `Ξ^𝒯(o) = Id` (Definition 2.7, `01-statements.tex:139`). -/
noncomputable def edgeProduct {d : ℕ} (Ξ : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ) (v : T.V) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((T.path v).edges.reverse.map Ξ).prod

end RootedMetricTree

end MatrixChaos
