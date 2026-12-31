module

import MatrixChaos.Provider.identDistrib_gram_leftBrownian_tree
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Analysis.Matrix.Order

/-! # `identDistrib_gram_leftBrownian_tree`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:194-199`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.11, `01-statements.tex:199`: the same for the matrices `e^{-c β² λ_i} 𝐇^𝒯(v_i)ᵗ 𝐇^𝒯(v_i)` at the
marked vertices of a tree. -/
theorem identDistrib_gram_leftBrownian_tree (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) {σΩ2' : ℝ}
    (hΩ' : 0 ≤ σΩ2') {β : ℝ} (hβ : β ≠ 0) {m : ℕ} (T : RootedMetricTree m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2)
    {Ω₀' : Type*} [MeasurableSpace Ω₀'] {P₀' : Measure Ω₀'} [IsProbabilityMeasure P₀']
    {G₀' : ℝ≥0 → Ω₀' → Matrix (Fin d) (Fin d) ℝ} (hG₀' : IsSlBrownian P₀' G₀' σS2 σΩ2')
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} (hΞ : IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ β))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ' : Sym2 T.V → Ω' → Matrix (Fin d) (Fin d) ℝ} (hΞ' : IsEdgeFamily T P' Ξ' P₀' (leftBrownian hG₀' β)) :
    IdentDistrib
      (fun ω i => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * T.height i)) •
        ((T.edgeProduct (fun E => Ξ E ω) (T.mark i))ᵀ * T.edgeProduct (fun E => Ξ E ω) (T.mark i)))
      (fun ω i => Real.exp (-(tensorC σS2 σΩ2' * β ^ 2 * T.height i)) •
        ((T.edgeProduct (fun E => Ξ' E ω) (T.mark i))ᵀ * T.edgeProduct (fun E => Ξ' E ω) (T.mark i))) P P' :=
  by exact MatrixChaos.Provider.identDistrib_gram_leftBrownian_tree hd hS hΩ hΩ' hβ T hG₀ hG₀' hΞ hΞ'

end MatrixChaos
