module

public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # `IsEdgeFamily`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:139`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Definition 2.7 (`01-statements.tex:139`): `(Ξ_E)_E` are independent random matrices indexed by
the edges of `𝒯` with `Ξ_E` of the law of `Y_{|E|}`, where `Y` is a family of random matrices on
`(Ω₀, P₀)`, given modulo null sets (as `leftBrownian hG β`, `brownianSL hG` are). -/
structure IsEdgeFamily {m : ℕ} (T : RootedMetricTree m) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ) :
    Prop where
  /-- The matrices of distinct edges are independent. -/
  indep : iIndepFun (fun E : T.G.edgeSet => Ξ E) P
  /-- `Ξ_E` has the law of `Y_{|E|}`. -/
  law : ∀ E ∈ T.G.edgeSet, IdentDistrib (Ξ E) (Y (T.len E).toNNReal) P P₀

end MatrixChaos
