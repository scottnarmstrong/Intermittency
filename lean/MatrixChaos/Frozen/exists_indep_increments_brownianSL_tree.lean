module

import MatrixChaos.Provider.exists_indep_increments_brownianSL_tree
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_path
public import MatrixChaos.Frozen.Defs.aHat
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.euclidNorm

/-! # `exists_indep_increments_brownianSL_tree`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:161`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open Classical in
/-- Proposition 2.8(iii) for (ii), first sentence: the increments of `v ↦ log |𝐅^𝒯(v) e|` along
the edges are independent, with the laws `𝒩(a |E|, b |E|)` (rendered as in
`exists_indep_increments_leftBrownian_tree`). -/
theorem exists_indep_increments_brownianSL_tree (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (T : RootedMetricTree m)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} (hΞ : IsEdgeFamily T P Ξ P₀ (brownianSL hG₀))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    ∃ ξ : Sym2 T.V → Ω → ℝ, iIndepFun (fun E : T.G.edgeSet => ξ E) P ∧
      (∀ E ∈ T.G.edgeSet,
        HasLaw (ξ E) (gaussianReal (aHat d * T.len E) (Real.toNNReal (bHat d * T.len E))) P) ∧
      ∀ v : T.V, ∀ᵐ ω ∂P, Real.log (euclidNorm (T.edgeProduct (fun E => Ξ E ω) v *ᵥ e)) =
        ∑ E ∈ (T.path v).edges.toFinset, ξ E ω :=
  by exact MatrixChaos.Provider.exists_indep_increments_brownianSL_tree hd hG₀ T hΞ he

end MatrixChaos
