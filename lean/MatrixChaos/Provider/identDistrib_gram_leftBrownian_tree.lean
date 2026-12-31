module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Analysis.Matrix.Order
import MatrixChaos.Lengths.GramSde.Law.Main.Final
import MatrixChaos.Lengths.GramSde.Tree.Rec

/-! Proof of `MatrixChaos.identDistrib_gram_leftBrownian_tree`.

`sections/06-pf-brownian.tex:47`, second half. By `ae_treeGram_eq_treeGramRec` the Gram matrices at the marked
vertices are a.s. one measurable function of the independent increments `R_E ≐ P_{|E|}`; the law of each `P_{|E|}` is
the same for the two drivers (`identDistrib_gramP_fdd`), so the joint laws of the increments agree.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.11, `01-statements.tex:199`: the same for the matrices `e^{-c β² λ_i} 𝐇^𝒯(v_i)ᵗ 𝐇^𝒯(v_i)` at the
marked vertices of a tree. -/
theorem identDistrib_gram_leftBrownian_tree (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) {σΩ2' : ℝ}
    (hΩ' : 0 ≤ σΩ2') {β : ℝ} (_hβ : β ≠ 0) {m : ℕ} (T : RootedMetricTree m)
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
        ((T.edgeProduct (fun E => Ξ' E ω) (T.mark i))ᵀ * T.edgeProduct (fun E => Ξ' E ω) (T.mark i))) P P' := by
  have := T.finite
  have : Fintype T.G.edgeSet := Fintype.ofFinite _
  obtain ⟨R, hRi, hRl, hRae⟩ := Cascade2.ae_treeGram_eq_treeGramRec T hd hG₀ β hΞ
  obtain ⟨R', hRi', hRl', hRae'⟩ := Cascade2.ae_treeGram_eq_treeGramRec T hd hG₀' β hΞ'
  have hE (E : T.G.edgeSet) : IdentDistrib (R E) (R' E) P P' :=
    ((hRl E E.2).trans (((identDistrib_gramP_fdd hd hS hΩ hΩ' hG₀ hG₀' β
      (fun _ : Fin 1 => (T.len E).toNNReal)).comp (measurable_pi_apply 0)))).trans (hRl' E E.2).symm
  have hlaw : HasLaw (fun ω (E : T.G.edgeSet) => R E ω) (Measure.pi fun E => P.map (R E)) P :=
    hRi.hasLaw_pi fun E => ⟨(hE E).aemeasurable_fst, rfl⟩
  have hlaw' : HasLaw (fun ω (E : T.G.edgeSet) => R' E ω) (Measure.pi fun E => P.map (R E)) P' :=
    (iIndepFun_iff_hasLaw_pi_pi (ι := T.G.edgeSet) (μ := fun E => P.map (R E))
      (X := fun E ω => R' E ω) (fun E =>
      ⟨(hE E).aemeasurable_snd, (hE E).map_eq.symm⟩)).1 hRi'
  have hΨ : Measurable fun (Q : T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ) (i : Fin m) =>
      Cascade2.treeGramRec T Q (T.mark i) :=
    measurable_pi_iff.2 fun i => Cascade2.measurable_treeGramRec T _
  have hmain := (hlaw.identDistrib hlaw').comp hΨ
  have hL : (fun ω i => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * T.height i)) •
        ((T.edgeProduct (fun E => Ξ E ω) (T.mark i))ᵀ * T.edgeProduct (fun E => Ξ E ω) (T.mark i))) =ᵐ[P]
      fun ω i => Cascade2.treeGramRec T (fun E : T.G.edgeSet => R E ω) (T.mark i) := by
    filter_upwards [hRae] with ω h
    funext i
    exact h (T.mark i)
  have hR : (fun ω i => Real.exp (-(tensorC σS2 σΩ2' * β ^ 2 * T.height i)) •
        ((T.edgeProduct (fun E => Ξ' E ω) (T.mark i))ᵀ * T.edgeProduct (fun E => Ξ' E ω) (T.mark i))) =ᵐ[P']
      fun ω i => Cascade2.treeGramRec T (fun E : T.G.edgeSet => R' E ω) (T.mark i) := by
    filter_upwards [hRae'] with ω h
    funext i
    exact h (T.mark i)
  exact ((IdentDistrib.of_ae_eq (hmain.aemeasurable_fst.congr hL.symm) hL).trans hmain).trans
    (IdentDistrib.of_ae_eq hmain.aemeasurable_snd hR.symm)

end MatrixChaos.Provider
