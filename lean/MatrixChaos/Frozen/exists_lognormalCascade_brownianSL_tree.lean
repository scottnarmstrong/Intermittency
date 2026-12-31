module

import MatrixChaos.Provider.exists_lognormalCascade_brownianSL_tree
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_path
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.euclidNorm

/-! # `exists_lognormalCascade_brownianSL_tree`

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
/-- Proposition 2.8(iii), last sentence: `(e^{-λ_i} |𝐅^𝒯(v_i) e|²)_i` is a scalar lognormal
cascade on `𝒯`: there are independent `N_E ≐ 𝒩(0, |E|)` such that, almost surely, for every
`i`, `e^{-λ_i} |𝐅^𝒯(v_i) e|² = ∏_{E ≺ v_i} exp(2 b^{1/2} N_E - 2 b |E|)`. -/
theorem exists_lognormalCascade_brownianSL_tree (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (T : RootedMetricTree m)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} (hΞ : IsEdgeFamily T P Ξ P₀ (brownianSL hG₀))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    ∃ N : Sym2 T.V → Ω → ℝ, iIndepFun (fun E : T.G.edgeSet => N E) P ∧
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P) ∧
      ∀ᵐ ω ∂P, ∀ i, Real.exp (-T.height i) *
          euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ 2 =
        ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
          Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E) :=
  by exact MatrixChaos.Provider.exists_lognormalCascade_brownianSL_tree hd hG₀ T hΞ he

end MatrixChaos
