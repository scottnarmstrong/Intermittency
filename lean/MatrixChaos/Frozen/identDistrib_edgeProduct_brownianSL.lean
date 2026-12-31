module

import MatrixChaos.Provider.identDistrib_edgeProduct_brownianSL
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `identDistrib_edgeProduct_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:147`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `01-statements.tex:147`: the joint law of `(𝐅^𝒯(v_i))_{1 ≤ i ≤ m}` depends on `𝒯` only through
the heights and branch heights of the marked vertices. -/
theorem identDistrib_edgeProduct_brownianSL (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} {T T' : RootedMetricTree m}
    (hh : T.height = T'.height) (hb : T.branchHeight = T'.branchHeight)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} (hΞ : IsEdgeFamily T P Ξ P₀ (brownianSL hG₀))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ' : Sym2 T'.V → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hΞ' : IsEdgeFamily T' P' Ξ' P₀ (brownianSL hG₀)) :
    IdentDistrib (fun ω i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))
      (fun ω i => T'.edgeProduct (fun E => Ξ' E ω) (T'.mark i)) P P' :=
  by exact MatrixChaos.Provider.identDistrib_edgeProduct_brownianSL hd hG₀ hh hb hΞ hΞ'

end MatrixChaos
