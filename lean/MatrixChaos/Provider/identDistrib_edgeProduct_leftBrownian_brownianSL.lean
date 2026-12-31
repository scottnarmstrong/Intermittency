module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Tree.Law.Transfer
import MatrixChaos.Frozen.identDistrib_leftBrownian_brownianSL

/-! Proof of `MatrixChaos.identDistrib_edgeProduct_leftBrownian_brownianSL`: `01-statements.tex:147`: if `𝖢 = Ĉ` and
`β = 1`, then `(𝐇^𝒯(v))_v` has the law of `(𝐅^𝒯(v))_v`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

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
  by
    refine Tree.identDistrib_edgeProduct T hΞ.indep hΞ'.indep fun E => ?_
    have h := (MatrixChaos.identDistrib_leftBrownian_brownianSL hd hG₀ 1 hG₀).2 (T.len E).toNNReal
    have hl : IdentDistrib (leftBrownian hG₀ 1 (T.len E).toNNReal)
        (brownianSL hG₀ (T.len E).toNNReal) P₀ P₀ := by
      simpa only [one_pow, Real.toNNReal_one, one_mul] using h
    exact (hΞ.law E E.2).trans (hl.trans (hΞ'.law E E.2).symm)

end MatrixChaos.Provider
