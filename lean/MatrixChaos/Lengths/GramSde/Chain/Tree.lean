module

public import MatrixChaos.Lengths.GramSde.Chain.Step
public import MatrixChaos.Tree.Cascade2.Increments
import MatrixChaos.Lengths.Law.LeftSymmetry
import MatrixChaos.Tree.Comb.Paths

/-! # The Gram matrices along a tree: independent increments

`sections/06-pf-brownian.tex:47`, second half of the proof of Proposition `p.bm.gram`. For an edge `E` from
`w'` to `w` put `P(w) = e^{-cβ²λ(w)} 𝐇^𝒯(w)ᵗ 𝐇^𝒯(w)`. With the order of the edges by depth and
`𝒢_E = edgePast`, `R_E = gramRatio` of `𝐇^𝒯(w')` and `Ξ_E` satisfies `P(w) = P(w')^{1/2} R_E P(w')^{1/2}`
almost surely; the `R_E` are independent and `R_E ≐ P_{|E|}`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped NNReal MatrixOrder

namespace MatrixChaos.Cascade2

variable {d m : ℕ} (T : RootedMetricTree m)

open Classical in
/-- The height `λ(v) = ∑_{E ≺ v} |E|` of a vertex (`T.height i` is the height of `T.mark i`). -/
@[expose] noncomputable def vertexHeight (v : T.V) : ℝ :=
  ∑ E ∈ (T.path v).edges.toFinset, T.len E

/-- The Gram matrix `e^{-c β² λ(v)} Ξ^𝒯(v)ᵗ Ξ^𝒯(v)` at the vertex `v`. -/
@[expose] noncomputable def treeGram (c β : ℝ) (A : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ)
    (v : T.V) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-(c * β ^ 2 * vertexHeight T v)) • ((T.edgeProduct A v)ᵀ * T.edgeProduct A v)

/-- The matrices of the edges before `E` (in the order of depth) are `past`-measurable for the
path to `v`, when `E` is at least as deep as the edge `s(v, w)` leaving `v` downwards. -/
private theorem edges_before {v w : T.V} (hlt : (T.path v).length < (T.path w).length)
    {E : T.G.edgeSet} (hr : edgeDepth T s(v, w) ≤ edgeDepth T E) (J : T.G.edgeSet)
    (hJ : J.val ∈ (T.path v).edges) : J ≠ E ∧ edgeDepth T J ≤ edgeDepth T E := by
  have hh := (edgeDepth_le T hJ).trans_lt hlt
  rw [← max_eq_right hlt.le, ← edgeDepth_mk] at hh
  exact ⟨fun heq => (not_lt_of_ge hr) (heq ▸ hh), hh.le.trans hr⟩

private theorem measurable_gramRatio {d : ℕ} (a b : ℝ) :
    Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      gramRatio a b p.1 p.2 := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let Φ (q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    b • ((q.1ᵀ * q.2 * q.1)ᵀ * (q.1ᵀ * q.2 * q.1))
  have hY : Continuous fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      q.1ᵀ * q.2 * q.1 :=
    (continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul continuous_fst
  have hΦ : Measurable Φ := ((hY.matrix_transpose.matrix_mul hY).const_smul b).measurable
  have hpair : Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      (gramFrame a p.1, p.2) :=
    ((measurable_gramFrame a).comp measurable_fst).prodMk measurable_snd
  have heq : (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => gramRatio a b p.1 p.2) =
      Φ ∘ fun p => (gramFrame a p.1, p.2) := rfl
  rw [heq]
  exact hΦ.comp hpair

private theorem det_edgeProduct_ne_zero {A : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ E ∈ T.G.edgeSet, (A E).det ≠ 0) (v : T.V) : (T.edgeProduct A v).det ≠ 0 := by
  apply path_induction T (fun v => (T.edgeProduct A v).det ≠ 0) _ _ v
  · have h := T.path_eq_of_isPath (Walk.IsPath.nil (G := T.G) (u := T.root))
    simp [RootedMetricTree.edgeProduct, h]
  · intro a b hab hp ih
    rw [edgeProduct_concat T hab hp, det_mul]
    exact mul_ne_zero (hA _ hab) ih

private theorem vertexHeight_eq {v w : T.V} (hadj : T.G.Adj v w) (hp : T.path w = (T.path v).concat hadj) :
    vertexHeight T w = vertexHeight T v + T.len s(v, w) := by
  classical
  have hn : s(v, w) ∉ (T.path v).edges := by
    have h := (T.path_isPath w).isTrail.edges_nodup
    rw [hp, Walk.edges_concat, List.nodup_concat] at h
    exact h.1
  rw [vertexHeight, vertexHeight, hp, Walk.edges_concat, List.concat_eq_append,
    List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.union_singleton, Finset.sum_insert (by simpa only [List.mem_toFinset] using hn)]
  ring

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {σS2 σΩ2 : ℝ}

open Classical in
/-- Per-edge Markov structure of the Gram process on a tree (06:47): `P(w) = P(w')^{1/2} R_E P(w')^{1/2}`
almost surely along every edge `E = s(w', w)` leading away from the root, where the `R_E` are
independent and `R_E ≐ P_{|E|}`. -/
theorem gramTree_increments (hd : 2 ≤ d) (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ β)) :
    ∃ R : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ,
      iIndepFun (fun E : T.G.edgeSet => R E) P ∧
      (∀ E ∈ T.G.edgeSet,
        IdentDistrib (R E) (gramP hG₀ β (T.len E).toNNReal) P P₀) ∧
      ∀ v w : T.V, T.G.Adj v w → (T.path v).length < (T.path w).length → ∀ᵐ ω ∂P,
        treeGram T (tensorC σS2 σΩ2) β (fun E => Ξ E ω) w =
          CFC.sqrt (treeGram T (tensorC σS2 σΩ2) β (fun E => Ξ E ω) v) * R s(v, w) ω *
            CFC.sqrt (treeGram T (tensorC σS2 σΩ2) β (fun E => Ξ E ω) v) := by
  have := T.finite
  obtain ⟨A, hAm, hAeq, hAlaw, hAi⟩ := exists_measurable_edgeFamily T hΞ
  have hdetall : ∀ᵐ ω ∂P, ∀ E : T.G.edgeSet, (A E ω).det ≠ 0 :=
    ae_all_iff.2 fun E => ae_det_ne_zero_of_identDistrib_leftBrownian hd hG₀ β (hAlaw E)
  have hAall := ae_all_iff.2 hAeq
  let c := tensorC σS2 σΩ2
  let depth (v : T.V) := (T.path v).length
  let Rv (v w : T.V) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    gramRatio (Real.exp (-(c * β ^ 2 * vertexHeight T v)))
      (Real.exp (-(c * β ^ 2 * ((T.len s(v, w)).toNNReal : ℝ))))
      (T.edgeProduct (fun E => A E ω) v) (A s(v, w) ω)
  let R : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ := Sym2.lift ⟨fun v w ω =>
    if depth v < depth w then Rv v w ω
    else if depth w < depth v then Rv w v ω else 1, by
      intro v w
      funext ω
      rcases lt_trichotomy (depth v) (depth w) with h | h | h
      · simp [h, not_lt_of_gt h]
      · simp [h]
      · simp [h, not_lt_of_gt h]⟩
  have hReq {v w : T.V} (h : depth v < depth w) (ω : Ω) : R s(v, w) ω = Rv v w ω := by
    simp [R, h]
  let past := edgePast T A
  have hpast := edgePast_le T hAm
  have hbase := indep_edgePast T hAm hAi
  have hHm {v w : T.V} (hlt : depth v < depth w) {E : T.G.edgeSet}
      (hr : edgeDepth T s(v, w) ≤ edgeDepth T E) :
      Measurable[past E] fun ω => T.edgeProduct (fun F => A F ω) v := by
    apply @measurable_edgeProduct d m T Ω (past E) A v
    intro F hF
    let F' : T.G.edgeSet := ⟨F, (T.path v).edges_subset_edgeSet hF⟩
    exact measurable_iff_comap_le.2 (comap_le_edgePast T (A := A) (edges_before T hlt hr F' hF))
  have hRm {F E : T.G.edgeSet} {v w : T.V} (hF : F.val = s(v, w)) (hlt : depth v < depth w)
      (hne : F ≠ E) (hr : edgeDepth T F ≤ edgeDepth T E) : Measurable[past E] (Rv v w) := by
    have hAF : Measurable[past E] (A s(v, w)) := by
      rw [← hF]
      exact measurable_iff_comap_le.2 (comap_le_edgePast T (A := A) ⟨hne, hr⟩)
    have hcomp : Rv v w = (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
        gramRatio (Real.exp (-(c * β ^ 2 * vertexHeight T v)))
          (Real.exp (-(c * β ^ 2 * ((T.len s(v, w)).toNNReal : ℝ)))) p.1 p.2) ∘
        fun ω => (T.edgeProduct (fun E => A E ω) v, A s(v, w) ω) := rfl
    rw [hcomp]
    exact (measurable_gramRatio _ _).comp ((hHm hlt (hF ▸ hr)).prodMk hAF)
  have hstep {v w : T.V} (hadj : T.G.Adj v w) (hlt : depth v < depth w) :
      Indep (MeasurableSpace.comap (R s(v, w)) inferInstance) (past ⟨s(v, w), hadj⟩) P ∧
      IdentDistrib (R s(v, w)) (gramP hG₀ β (T.len s(v, w)).toNNReal) P P₀ := by
    let E : T.G.edgeSet := ⟨s(v, w), hadj⟩
    have hRE : R s(v, w) = Rv v w := funext (hReq hlt)
    have ha := Real.exp_pos (-(c * β ^ 2 * vertexHeight T v))
    have hconj : ∀ O ∈ orthogonalGroup (Fin d) ℝ,
        IdentDistrib (fun ω => O * A E ω * Oᵀ) (A E) P P := by
      intro O hO
      have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
        inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
      have hφ : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => O * M * Oᵀ :=
        (continuous_const.matrix_mul continuous_id |>.matrix_mul continuous_const).measurable
      exact ((hAlaw E).comp hφ).trans
        ((Lengths.identDistrib_conj_leftBrownian hd hG₀ β _ hO).trans (hAlaw E).symm)
    obtain ⟨h1, h2⟩ := indep_identDistrib_gramRatio (𝒢 := past E) (hpast E) (hAm E)
      (hHm hlt le_rfl) ha (Real.exp (-(c * β ^ 2 * ((T.len s(v, w)).toNNReal : ℝ)))) (hbase E) hconj
    rw [hRE]
    exact ⟨h1, h2.trans ((hAlaw E).comp (measurable_smul_transpose_mul _))⟩
  have hi (E : T.G.edgeSet) :
      Indep (MeasurableSpace.comap (R E) inferInstance) (past E) P ∧
      IdentDistrib (R E) (gramP hG₀ β (T.len E).toNNReal) P P₀ := by
    obtain ⟨v, w, hE, hlt⟩ := exists_depth_lt_of_mem_edgeSet T E
    have ha : s(v, w) ∈ T.G.edgeSet := hE ▸ E.property
    have hadj : T.G.Adj v w := ha
    have hE' : E = ⟨s(v, w), hadj⟩ := Subtype.ext hE
    rw [hE']
    exact hstep hadj hlt
  have hle (F E : T.G.edgeSet) (hne : F ≠ E) (hr : edgeDepth T F ≤ edgeDepth T E) :
      MeasurableSpace.comap (R F) inferInstance ≤ past E := by
    obtain ⟨v, w, hF, hlt⟩ := exists_depth_lt_of_mem_edgeSet T F
    apply measurable_iff_comap_le.mp
    have hRF : R F = Rv v w := by rw [hF]; exact funext (hReq hlt)
    rw [hRF]
    exact hRm hF hlt hne hr
  refine ⟨R, iIndepFun_of_rank (fun E : T.G.edgeSet => edgeDepth T E) past (fun E => (hi E).1) hle,
    fun E hE => (hi ⟨E, hE⟩).2, ?_⟩
  intro v w hadj hlt
  filter_upwards [hAall, hdetall] with ω heq hdet
  have hp := path_concat_of_depth_lt T hadj hlt
  have heqv (u : T.V) : T.edgeProduct (fun E => Ξ E ω) u = T.edgeProduct (fun E => A E ω) u :=
    edgeProduct_congr T fun E hE => heq ⟨E, (T.path u).edges_subset_edgeSet hE⟩
  have hH := det_edgeProduct_ne_zero T (A := fun E => A E ω) (fun F hF => hdet ⟨F, hF⟩) v
  have hlen := Real.coe_toNNReal _ (T.len_nonneg s(v, w) hadj)
  have hfac := gramRatio_factor (Real.exp (-(c * β ^ 2 * ((T.len s(v, w)).toNNReal : ℝ))))
    (Real.exp_pos (-(c * β ^ 2 * vertexHeight T v))) hH (A s(v, w) ω)
  simp only [treeGram, heqv, edgeProduct_concat T hadj hp, vertexHeight_eq T hadj hp, hReq hlt]
  rw [← hfac, ← Real.exp_add, hlen]
  congr 2
  simp only [c]
  ring

end MatrixChaos.Cascade2
