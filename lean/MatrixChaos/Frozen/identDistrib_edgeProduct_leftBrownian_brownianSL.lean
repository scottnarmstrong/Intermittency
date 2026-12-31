module

import MatrixChaos.Provider.identDistrib_edgeProduct_leftBrownian_brownianSL
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian

/-! # `identDistrib_edgeProduct_leftBrownian_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:147`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `01-statements.tex:147`: if `𝖢 = Ĉ` and `β = 1`, then `(𝐇^𝒯(v))_v` has the law of `(𝐅^𝒯(v))_v`. -/
theorem identDistrib_edgeProduct_leftBrownian_brownianSL (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (T : RootedMetricTree m)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ 1))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ' : Sym2 T.V → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hΞ' : IsEdgeFamily T P' Ξ' P₀ (brownianSL hG₀)) :
    IdentDistrib (fun ω v => T.edgeProduct (fun E => Ξ E ω) v)
      (fun ω v => T.edgeProduct (fun E => Ξ' E ω) v) P P' :=
  by exact MatrixChaos.Provider.identDistrib_edgeProduct_leftBrownian_brownianSL hd hG₀ T hΞ hΞ'

end MatrixChaos
