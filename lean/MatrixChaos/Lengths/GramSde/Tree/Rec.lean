module

public import MatrixChaos.Lengths.GramSde.Chain.Tree
import MatrixChaos.Lengths.GramSde.Unique.Sqrt
import MatrixChaos.Tree.Comb.Paths

/-! # The Gram matrices along a tree are a deterministic function of the increments

`sections/06-pf-brownian.tex:47`, second half. `treeGramRec R v` is the matrix obtained by the
recursion `Q(root) = 1`, `Q(w) = Q(v)^{1/2} R_{s(v,w)} Q(v)^{1/2}` along the path to `v`. By
`gramTree_increments`, `treeGram` of the edge family is almost surely `treeGramRec` of the
increments `R_E`; the map `R ↦ treeGramRec R v` is measurable.
-/

public section

open MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped NNReal MatrixOrder

namespace MatrixChaos.Cascade2

variable {d m : ℕ} (T : RootedMetricTree m)

/-- The recursion `Q_nil = 1`, `Q_{p·(v,w)} = Q_p^{1/2} R_{s(v,w)} Q_p^{1/2}` along a walk. -/
@[expose] noncomputable def walkGram (R : T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ) {a b : T.V}
    (p : T.G.Walk a b) : Matrix (Fin d) (Fin d) ℝ :=
  p.concatRec (motive := fun _ _ _ => Matrix (Fin d) (Fin d) ℝ) 1
    (fun {_ v' w'} _ h ih => CFC.sqrt ih * R ⟨s(v', w'), h⟩ * CFC.sqrt ih)

/-- The Gram matrix at the vertex `v` produced by the increments `R`. -/
@[expose] noncomputable def treeGramRec (R : T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ) (v : T.V) :
    Matrix (Fin d) (Fin d) ℝ :=
  walkGram T R (T.path v)

private theorem walkGram_concat (R : T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ) {a v w : T.V}
    (p : T.G.Walk a v) (h : T.G.Adj v w) :
    walkGram T R (p.concat h) =
      CFC.sqrt (walkGram T R p) * R ⟨s(v, w), h⟩ * CFC.sqrt (walkGram T R p) :=
  Walk.concatRec_concat (motive := fun _ _ _ => Matrix (Fin d) (Fin d) ℝ) _ _ p h

private theorem measurable_mul_pair :
    Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => p.1 * p.2 := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact (continuous_fst.matrix_mul continuous_snd).measurable

private theorem measurable_walkGram {a b : T.V} (p : T.G.Walk a b) :
    Measurable fun R : T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ => walkGram T R p := by
  induction p using Walk.concatRec with
  | Hnil => exact measurable_const
  | Hconcat q h ih =>
    simp only [walkGram_concat]
    have hs := gramSqrt_measurable ih
    exact measurable_mul_pair.comp
      ((measurable_mul_pair.comp (hs.prodMk (measurable_pi_apply _))).prodMk hs)

theorem measurable_treeGramRec (v : T.V) :
    Measurable fun R : T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ => treeGramRec T R v :=
  measurable_walkGram T _

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {σS2 σΩ2 : ℝ}

/-- Almost surely, the Gram matrices of the edge family are `treeGramRec` of the increments. -/
theorem ae_treeGram_eq_treeGramRec (hd : 2 ≤ d) (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ β)) :
    ∃ R : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ,
      iIndepFun (fun E : T.G.edgeSet => R E) P ∧
      (∀ E ∈ T.G.edgeSet, IdentDistrib (R E) (gramP hG₀ β (T.len E).toNNReal) P P₀) ∧
      ∀ᵐ ω ∂P, ∀ v : T.V, treeGram T (tensorC σS2 σΩ2) β (fun E => Ξ E ω) v =
        treeGramRec T (fun E : T.G.edgeSet => R E ω) v := by
  obtain ⟨R, hRi, hRl, hR⟩ := gramTree_increments T hd hG₀ β hΞ
  have := T.finite
  refine ⟨R, hRi, hRl, ?_⟩
  have h := ae_all_iff.2 fun v : T.V => ae_all_iff.2 fun w : T.V =>
    ae_all_iff.2 fun hadj : T.G.Adj v w => ae_all_iff.2 fun hlt : (T.path v).length <
      (T.path w).length => hR v w hadj hlt
  filter_upwards [h] with ω hω v
  refine path_induction T (fun v => treeGram T (tensorC σS2 σΩ2) β (fun E => Ξ E ω) v =
    treeGramRec T (fun E : T.G.edgeSet => R E ω) v) ?_ ?_ v
  · have h0 := T.path_eq_of_isPath (Walk.IsPath.nil (G := T.G) (u := T.root))
    simp [treeGram, treeGramRec, walkGram, vertexHeight, RootedMetricTree.edgeProduct, h0]
  · intro v w hadj hp ih
    have hlt : (T.path v).length < (T.path w).length := by simp [hp]
    rw [hω v w hadj hlt, treeGramRec, hp, walkGram_concat, ← treeGramRec, ih]
