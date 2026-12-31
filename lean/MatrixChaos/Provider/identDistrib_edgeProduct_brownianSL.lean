module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Tree.Law.Covariance
import MatrixChaos.Tree.Law.Joint
import MatrixChaos.Tree.Law.Transfer
import MatrixChaos.Frozen.identDistrib_leftBrownian_brownianSL
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Common.Law.Convergence

/-! Proof of `MatrixChaos.identDistrib_edgeProduct_brownianSL`: `01-statements.tex:147`: the joint law of
`(𝐅^𝒯(v_i))_i` depends on `𝒯` only through the heights and branch heights of the marked vertices. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem identDistrib_markedLeftProduct_of_edgeFamily (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (T : RootedMetricTree m)
    [Fintype (Sym2 T.V)] {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (brownianSL hG₀)) :
    IdentDistrib (fun ω i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))
      (fun ω i => T.edgeProduct (fun E => leftBrownian hG₀ 1 (T.len E).toNNReal (ω E)) (T.mark i))
      P (Measure.pi fun _ : Sym2 T.V => P₀) := by
  let Y (E : Sym2 T.V) := leftBrownian hG₀ 1 (T.len E).toNNReal
  have hm (E : Sym2 T.V) : AEMeasurable (Y E) P₀ :=
    (leftBrownian_spec hG₀ 1 (T.len E).toNNReal).1.aemeasurable
  have hi := (iIndepFun_pi hm).precomp (g := fun E : T.G.edgeSet => E.val) Subtype.val_injective
  have hl := Tree.identDistrib_edgeProduct T (Ξ' := fun E (ω : Sym2 T.V → Ω₀) => Y E (ω E))
    hΞ.indep hi (fun E => by
      have h := (MatrixChaos.identDistrib_leftBrownian_brownianSL hd hG₀ 1 hG₀).2 (T.len E).toNNReal
      have he : IdentDistrib (Y E) (brownianSL hG₀ (T.len E).toNNReal) P₀ P₀ := by
        simpa only [one_pow, Real.toNNReal_one, one_mul] using h
      exact (hΞ.law E E.2).trans (he.symm.trans (Tree.identDistrib_edgeEval (hm E) E.val).symm))
  exact hl.comp (Measurable.of_eval fun i => measurable_pi_apply (T.mark i))

/-- `01-statements.tex:147`: the joint law of `(𝐅^𝒯(v_i))_{1 ≤ i ≤ m}` depends on `𝒯` only through the heights and
branch heights of the marked vertices. -/
theorem identDistrib_edgeProduct_brownianSL (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} {T T' : RootedMetricTree m}
    (hh : T.height = T'.height) (hb : T.branchHeight = T'.branchHeight)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} (hΞ : IsEdgeFamily T P Ξ P₀ (brownianSL hG₀))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ' : Sym2 T'.V → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hΞ' : IsEdgeFamily T' P' Ξ' P₀ (brownianSL hG₀)) :
    IdentDistrib (fun ω i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))
      (fun ω i => T'.edgeProduct (fun E => Ξ' E ω) (T'.mark i)) P P' :=
  by
    classical
    let : Finite T.V := T.finite
    let : Finite T'.V := T'.finite
    let : Fintype (Sym2 T.V) := Fintype.ofFinite _
    let : Fintype (Sym2 T'.V) := Fintype.ofFinite _
    exact (identDistrib_markedLeftProduct_of_edgeFamily hd hG₀ T hΞ).trans
      ((Tree.identDistrib_markedLeftProducts (β := 1) T T' hG₀ hh hb).trans
        (identDistrib_markedLeftProduct_of_edgeFamily hd hG₀ T' hΞ').symm)

end MatrixChaos.Provider
