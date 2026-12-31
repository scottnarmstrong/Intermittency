module

import MatrixChaos.Provider.exists_indep_increments_leftBrownian_tree
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_path
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorA
public import MatrixChaos.Frozen.Defs.tensorB

/-! # `exists_indep_increments_leftBrownian_tree`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:154`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {σS2 σΩ2 : ℝ}

open Classical in
/-- Proposition 2.8(ii), first sentence: the increments of `v ↦ log |𝐇^𝒯(v) e|` along the
edges of `𝒯` are independent, the increment along `E` with the law
`𝒩(β² a(𝖢) |E|, β² b(𝖢) |E|)`. Rendered as: there are independent `ξ_E` with these laws and
`log |𝐇^𝒯(v) e| = ∑_{E ≺ v} ξ_E` almost surely for every vertex `v` (so `ξ_E` is the increment
along `E`). -/
theorem exists_indep_increments_leftBrownian_tree (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ) {m : ℕ}
    (T : RootedMetricTree m) {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ β)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    ∃ ξ : Sym2 T.V → Ω → ℝ, iIndepFun (fun E : T.G.edgeSet => ξ E) P ∧
      (∀ E ∈ T.G.edgeSet, HasLaw (ξ E) (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * T.len E)
        (Real.toNNReal (β ^ 2 * tensorB d σS2 * T.len E))) P) ∧
      ∀ v : T.V, ∀ᵐ ω ∂P, Real.log (euclidNorm (T.edgeProduct (fun E => Ξ E ω) v *ᵥ e)) =
        ∑ E ∈ (T.path v).edges.toFinset, ξ E ω :=
  by exact MatrixChaos.Provider.exists_indep_increments_leftBrownian_tree hd hS hΩ hne hG₀ β T hΞ he

end MatrixChaos
