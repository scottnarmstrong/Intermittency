module

public import IntermittentField.Genealogy.Split.Basic
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # The induction predicate of Lemma 9.2 (`06:50-96`)

`GnsplitL2 d cstar k` is Lemma 9.2 (`l.gen.split`) for `k` cells, (e.gen.split) in the form that
`gnsplit_l2_of_laws` concludes and `tendsto_cells_translated` consumes: for every sequence of models, laws `μ N`
and offsets as in `tendsto_cells_translated`, every tree and edge family realizing the limit heights, and every
bounded continuous `f`, `E |π_U f - π f|² → 0`. It is an internal predicate for the strong induction on `k`;
the public result `gnsplit_main` states it with the binders written out. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

/-- **Lemma 9.2 for `k` cells** (the induction predicate): the binders `K R … hlim` are those of
`tendsto_cells_translated`. -/
@[expose] def GnsplitL2 (d : ℕ) (cstar : ℝ) (k : ℕ) : Prop :=
  ∀ (hd : 2 ≤ d), 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ (hk : 1 ≤ k) (K R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (hϱ : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j))),
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree k), T.height = (fun i ↦ lam i i) →
      T.branchHeight = lam →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
    ∀ f : (Fin k → Mat d) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ u, (∫ ω, f (gnsplitB (M N) (m N) (n N) (r N) u ω) ∂(M N).P.toMeasure -
        ∫ ω, f (fun i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0)

end IntermittentField
