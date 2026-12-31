module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.tensorA
import MatrixChaos.Tree.Comb.Paths
import MatrixChaos.Frozen.indep_log_norm_leftBrownian
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Frozen.leftBrownian_spec
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Independent log-length increments along root paths -/

public section

open MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped NNReal

namespace MatrixChaos.Cascade2

variable {d m : ℕ} (T : RootedMetricTree m)

private theorem depth_le_of_mem_support {v w : T.V} (hw : w ∈ (T.path v).support) :
    (T.path w).length ≤ (T.path v).length := by
  classical
  rw [T.path_eq_takeUntil hw]
  exact (T.path v).length_takeUntil_le_length hw

/-- The path to `w` extends the path to `v` when `w` is adjacent to `v` and deeper. -/
theorem path_concat_of_depth_lt {v w : T.V} (h : T.G.Adj v w)
    (hlt : (T.path v).length < (T.path w).length) :
    T.path w = (T.path v).concat h := by
  apply T.path_eq_of_isPath
  exact (T.path_isPath v).concat (fun hw => (not_le_of_gt hlt) (depth_le_of_mem_support T hw)) h

/-- Adjacent vertices have different depths. -/
theorem adj_depth_ne {v w : T.V} (h : T.G.Adj v w) :
    (T.path v).length ≠ (T.path w).length := by
  have hd (x : T.V) : (T.path x).length = T.G.dist T.root x := by
    obtain ⟨p, hp, hl⟩ := (T.isTree.connected T.root x).exists_path_of_dist
    rw [T.path_eq_of_isPath hp, hl]
  rw [hd, hd]
  exact T.isTree.dist_ne_of_adj T.root h

/-- Every edge joins a vertex to a strictly deeper one. -/
theorem exists_depth_lt_of_mem_edgeSet (E : T.G.edgeSet) :
    ∃ v w : T.V, E.val = s(v, w) ∧ (T.path v).length < (T.path w).length := by
  let v := E.val.out.1
  let w := E.val.out.2
  have hvw : E.val = s(v, w) := E.val.out_eq.symm
  have ha : s(v, w) ∈ T.G.edgeSet := hvw ▸ E.property
  rcases (adj_depth_ne T ha).lt_or_gt with h | h
  · exact ⟨v, w, hvw, h⟩
  · exact ⟨w, v, hvw.trans (Sym2.eq_swap), h⟩

/-- The edge product to the child `w` is the edge matrix times that to its parent `v`. -/
theorem edgeProduct_concat {v w : T.V} (h : T.G.Adj v w)
    (hp : T.path w = (T.path v).concat h) (A : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ) :
    T.edgeProduct A w = A s(v, w) * T.edgeProduct A v := by
  simp [RootedMetricTree.edgeProduct, hp, Walk.edges_concat, List.concat_eq_append]

/-- Induction along root paths. -/
theorem path_induction (p : T.V → Prop) (hroot : p T.root)
    (hstep : ∀ {v w : T.V} (h : T.G.Adj v w),
      T.path w = (T.path v).concat h → p v → p w) (w : T.V) : p w := by
  have aux {a b : T.V} (q : T.G.Walk a b) :
      a = T.root → q.IsPath → p b := by
    induction q using Walk.concatRec with
    | Hnil => rintro rfl _; exact hroot
    | Hconcat q h ih =>
      rintro rfl hp
      obtain ⟨hq, _⟩ := (Walk.isPath_concat h).mp hp
      exact hstep h (by rw [T.path_eq_of_isPath hp, T.path_eq_of_isPath hq]) (ih rfl hq)
  exact aux (T.path w) rfl (T.path_isPath w)

/-- The depth of an edge: the larger depth of its two endpoints. -/
noncomputable def edgeDepth (E : Sym2 T.V) : ℕ := by
  classical
  exact E.toFinset.sup fun v => (T.path v).length

/-- The depth of `s(v, w)` is the larger of the two depths. -/
theorem edgeDepth_mk (v w : T.V) :
    edgeDepth T s(v, w) = max (T.path v).length (T.path w).length := by
  classical
  rw [edgeDepth, Sym2.toFinset_mk_eq, Finset.sup_insert, Finset.sup_singleton]

/-- An edge on the path to `v` is at most as deep as `v`. -/
theorem edgeDepth_le {E : Sym2 T.V} {v : T.V} (hE : E ∈ (T.path v).edges) :
    edgeDepth T E ≤ (T.path v).length := by
  classical
  unfold edgeDepth
  apply Finset.sup_le
  intro w hw
  exact depth_le_of_mem_support T
    (Walk.mem_support_of_mem_edges hE (Sym2.mem_toFinset.mp hw))

/-- The edge product to `v` depends only on the edges of the path to `v`. -/
theorem edgeProduct_congr {v : T.V}
    {A B : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ E ∈ (T.path v).edges, A E = B E) :
    T.edgeProduct A v = T.edgeProduct B v := by
  unfold RootedMetricTree.edgeProduct
  rw [List.map_congr_left]
  simpa only [List.mem_reverse] using h

/-- The edge product to `v` is measurable when the matrices of the edges of the path are. -/
theorem measurable_edgeProduct {Ω : Type*} [MeasurableSpace Ω]
    {A : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} {v : T.V}
    (hA : ∀ E ∈ (T.path v).edges, Measurable (A E)) :
    Measurable fun ω => T.edgeProduct (fun E => A E ω) v := by
  have hp (es : List (Sym2 T.V)) (hs : ∀ E ∈ es, Measurable (A E)) :
      Measurable fun ω => (es.map fun E => A E ω).prod := by
    induction es with
    | nil => exact measurable_const
    | cons E es ih =>
      have hE := hs E (List.mem_cons_self ..)
      have hrs := ih fun F hF => hs F (List.mem_cons_of_mem _ hF)
      apply Measurable.of_eval_matrix
      intro i j
      simpa only [List.map_cons, List.prod_cons, Matrix.mul_apply, Pi.mul_apply] using
        Finset.measurable_sum Finset.univ (fun k _ =>
          (hE.eval_matrix (i := i) (j := k)).mul (hrs.eval_matrix (i := k) (j := j)))
  exact hp (T.path v).edges.reverse (by simpa only [List.mem_reverse] using hA)

private theorem measurable_path_mulVec {Ω : Type*} [MeasurableSpace Ω]
    {A : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} {v : T.V} (e : Fin d → ℝ)
    (hA : ∀ E ∈ (T.path v).edges, Measurable (A E)) :
    Measurable fun ω => T.edgeProduct (fun E => A E ω) v *ᵥ e := by
  have hm := measurable_edgeProduct T hA
  apply Measurable.of_eval
  intro i
  exact Finset.measurable_sum Finset.univ fun j _ =>
    (hm.eval_matrix (i := i) (j := j)).mul (measurable_const (a := e j))

private theorem euclidNorm_pos {e : Fin d → ℝ} (he : e ≠ 0) : 0 < euclidNorm e :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (e i))
    (Ne.symm fun h => he (dotProduct_self_eq_zero.1 h)))

private theorem path_mulVec_ne_zero {A : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ E ∈ T.G.edgeSet, (A E).det ≠ 0) {e : Fin d → ℝ} (he : e ≠ 0) (v : T.V) :
    T.edgeProduct A v *ᵥ e ≠ 0 := by
  apply path_induction T (fun v => T.edgeProduct A v *ᵥ e ≠ 0) _ _ v
  · have h := T.path_eq_of_isPath (Walk.IsPath.nil (G := T.G) (u := T.root))
    simpa [RootedMetricTree.edgeProduct, h] using he
  · intro a b hab hp ih
    rw [edgeProduct_concat T hab hp, ← mulVec_mulVec]
    intro hzero
    exact ih ((mulVec_injective_of_det_ne_zero (hA _ hab)) (hzero.trans (mulVec_zero _).symm))

/-- Independence from ranked pasts: `X i` is independent of a `σ`-algebra containing every `X j`
of smaller or equal rank. -/
theorem iIndepFun_of_rank {ι Ω : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ i, Ω → β i} (rank : ι → ℕ) (past : ι → MeasurableSpace Ω)
    (hind : ∀ i, Indep (MeasurableSpace.comap (X i) inferInstance) (past i) P)
    (hle : ∀ i j, i ≠ j → rank i ≤ rank j →
      MeasurableSpace.comap (X i) inferInstance ≤ past j) :
    iIndepFun X P := by
  classical
  rw [iIndepFun_iff]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro f hf
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj, hjmax⟩ := s.exists_max_image rank hs
      have hjs : j ∉ s.erase j := Finset.notMem_erase j s
      have hsplit := Finset.insert_erase hj
      have hm : MeasurableSet[past j] (⋂ i ∈ s.erase j, f i) :=
        MeasurableSet.biInter (s.erase j).countable_toSet fun i hi =>
          hle i j (Finset.mem_erase.mp hi).1 (hjmax i (Finset.mem_of_mem_erase hi)) _
            (hf i (Finset.mem_of_mem_erase hi))
      calc
        P (⋂ i ∈ s, f i) = P (f j ∩ ⋂ i ∈ s.erase j, f i) := by
          exact (congrArg (fun t : Finset ι => P (⋂ i ∈ t, f i)) hsplit).symm.trans
            (congrArg P (Finset.set_biInter_insert _ _ _))
        _ = P (f j) * P (⋂ i ∈ s.erase j, f i) :=
          (Indep_iff _ _ _).1 (hind j) _ _ (hf j hj) hm
        _ = ∏ i ∈ s, P (f i) := by
          rw [ih _ (Finset.erase_ssubset hj) (fun i hi => hf i (Finset.mem_of_mem_erase hi))]
          exact (Finset.prod_insert (f := fun i => P (f i)) hjs).symm.trans
            (congrArg (fun t : Finset ι => ∏ i ∈ t, P (f i)) hsplit)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- The `σ`-algebra generated by the matrices of the edges before `E` in the order of `edgeDepth`
(the `𝒢_E` of 06:47). -/
@[expose] def edgePast {Ω β : Type*} [MeasurableSpace β] (A : Sym2 T.V → Ω → β)
    (E : T.G.edgeSet) : MeasurableSpace Ω :=
  ⨆ F : T.G.edgeSet, ⨆ (_ : F ≠ E ∧ edgeDepth T F ≤ edgeDepth T E),
    MeasurableSpace.comap (A F) inferInstance

theorem comap_le_edgePast {Ω β : Type*} [MeasurableSpace β] {A : Sym2 T.V → Ω → β}
    {F E : T.G.edgeSet} (h : F ≠ E ∧ edgeDepth T F ≤ edgeDepth T E) :
    MeasurableSpace.comap (A F) inferInstance ≤ edgePast T A E :=
  le_iSup_of_le F (le_iSup_of_le h le_rfl)

theorem edgePast_le {Ω β : Type*} [MeasurableSpace β] [mΩ : MeasurableSpace Ω]
    {A : Sym2 T.V → Ω → β} (hA : ∀ E : T.G.edgeSet, Measurable (A E)) (E : T.G.edgeSet) :
    edgePast T A E ≤ mΩ :=
  iSup_le fun F => iSup_le fun _ => (hA F).comap_le

theorem indep_edgePast {Ω β : Type*} [MeasurableSpace β] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Sym2 T.V → Ω → β} (hA : ∀ E : T.G.edgeSet, Measurable (A E))
    (hi : iIndepFun (fun E : T.G.edgeSet => A E) P) (E : T.G.edgeSet) :
    Indep (MeasurableSpace.comap (A E) inferInstance) (edgePast T A E) P := by
  have hh := indep_iSup_of_disjoint (fun F => (hA F).comap_le) hi.iIndep
    (S := {E}) (T := {F | F ≠ E ∧ edgeDepth T F ≤ edgeDepth T E})
    (by simp [Set.disjoint_singleton_left])
  simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, edgePast, Set.mem_ofPred_eq] using hh

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {σS2 σΩ2 : ℝ}

omit [IsProbabilityMeasure P₀] [IsProbabilityMeasure P] in
/-- An edge family has a measurable modification, which is again an edge family. -/
theorem exists_measurable_edgeFamily {Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ}
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ} (hΞ : IsEdgeFamily T P Ξ P₀ Y) :
    ∃ A : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ E : T.G.edgeSet, Measurable (A E)) ∧
      (∀ E : T.G.edgeSet, Ξ E =ᵐ[P] A E) ∧
      (∀ E : T.G.edgeSet, IdentDistrib (A E) (Y (T.len E).toNNReal) P P₀) ∧
      iIndepFun (fun E : T.G.edgeSet => A E) P := by
  classical
  let A (E : Sym2 T.V) : Ω → Matrix (Fin d) (Fin d) ℝ :=
    if hE : E ∈ T.G.edgeSet then (hΞ.law E hE).aemeasurable_fst.mk (Ξ E) else fun _ => 1
  have hAeq (E : T.G.edgeSet) : Ξ E =ᵐ[P] A E := by
    simpa only [A, dite_eq_left E.property] using (hΞ.law E E.property).aemeasurable_fst.ae_eq_mk
  refine ⟨A, fun E => ?_, hAeq, fun E => ?_, hΞ.indep.congr hAeq⟩
  · simpa only [A, dite_eq_left E.property] using
      (hΞ.law E E.property).aemeasurable_fst.measurable_mk
  · exact (IdentDistrib.of_ae_eq (hΞ.law E E.property).aemeasurable_fst (hAeq E)).symm.trans
      (hΞ.law E E.property)

omit [IsProbabilityMeasure P] in
/-- A matrix with the law of `𝐇_δ` (left Brownian motion) is a.s. invertible. -/
theorem ae_det_ne_zero_of_identDistrib_leftBrownian (hd : 2 ≤ d)
    (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ) {A : Ω → Matrix (Fin d) (Fin d) ℝ} {δ : ℝ≥0}
    (h : IdentDistrib A (leftBrownian hG₀ β δ) P P₀) : ∀ᵐ ω ∂P, (A ω).det ≠ 0 := by
  apply h.symm.ae_snd (p := fun M => M.det ≠ 0)
    (measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const).compl
  exact (Brownian.ae_det_dyadicLimit hd hG₀ β _ (leftBrownian_spec hG₀ β _).1).mono
    fun _ h => h.trans_ne (Real.exp_ne_zero _)

open Classical in
/-- The root path log-lengths decompose into independent Gaussian increments, and every
vertex vector has strictly positive length almost surely. -/
theorem leftCascade (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ)
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P Ξ P₀ (leftBrownian hG₀ β)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    ∃ ξ : Sym2 T.V → Ω → ℝ, iIndepFun (fun E : T.G.edgeSet => ξ E) P ∧
      (∀ E ∈ T.G.edgeSet, HasLaw (ξ E) (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * T.len E)
        (Real.toNNReal (β ^ 2 * tensorB d σS2 * T.len E))) P) ∧
      ∀ v : T.V, ∀ᵐ ω ∂P,
        0 < euclidNorm (T.edgeProduct (fun E => Ξ E ω) v *ᵥ e) ∧
        Real.log (euclidNorm (T.edgeProduct (fun E => Ξ E ω) v *ᵥ e)) =
          ∑ E ∈ (T.path v).edges.toFinset, ξ E ω := by
  classical
  have := T.finite
  obtain ⟨A, hAm, hAeq, hAlaw, hAi⟩ := exists_measurable_edgeFamily T hΞ
  have hdet (E : T.G.edgeSet) : ∀ᵐ ω ∂P, (A E ω).det ≠ 0 :=
    ae_det_ne_zero_of_identDistrib_leftBrownian hd hG₀ β (hAlaw E)
  have hAall := ae_all_iff.2 hAeq
  have hdetall := ae_all_iff.2 hdet
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at he
  let Y (v : T.V) (ω : Ω) := T.edgeProduct (fun E => A E ω) v *ᵥ e
  let len (v : T.V) (ω : Ω) := euclidNorm (Y v ω)
  let L (v : T.V) (ω : Ω) := Real.log (len v ω)
  let depth (v : T.V) := (T.path v).length
  let ξ : Sym2 T.V → Ω → ℝ := Sym2.lift ⟨fun v w ω =>
    if depth v < depth w then Real.log (len w ω / len v ω)
    else if depth w < depth v then Real.log (len v ω / len w ω) else 0, by
      intro v w
      funext ω
      rcases lt_trichotomy (depth v) (depth w) with h | h | h
      · simp [h, not_lt_of_gt h]
      · simp [h]
      · simp [h, not_lt_of_gt h]⟩
  have hξeq {v w : T.V} (h : depth v < depth w) (ω : Ω) :
      ξ s(v, w) ω = Real.log (len w ω / len v ω) := by
    simp [ξ, h]
  have hnorm : Measurable (euclidNorm : (Fin d → ℝ) → ℝ) := by
    change Measurable (fun v : Fin d → ℝ => Real.sqrt (∑ i, v i * v i))
    fun_prop
  let past := edgePast T A
  have hpast := edgePast_le T hAm
  have hbase := indep_edgePast T hAm hAi
  have hYm (E : T.G.edgeSet) (v : T.V)
      (h : ∀ F : T.G.edgeSet, F.val ∈ (T.path v).edges →
        F ≠ E ∧ edgeDepth T F ≤ edgeDepth T E) : Measurable[past E] (Y v) := by
    apply @measurable_path_mulVec d m T Ω (past E) A v e
    intro F hF
    let F' : T.G.edgeSet := ⟨F, (T.path v).edges_subset_edgeSet hF⟩
    exact measurable_iff_comap_le.2 (comap_le_edgePast T (A := A) (h F' hF))
  have hstep {v w : T.V} (h : T.G.Adj v w) (hlt : depth v < depth w) :
      let E : T.G.edgeSet := ⟨s(v, w), h⟩
      Indep (MeasurableSpace.comap (ξ E) inferInstance) (past E) P ∧
      HasLaw (ξ E) (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * T.len E)
        (Real.toNNReal (β ^ 2 * tensorB d σS2 * T.len E))) P := by
    let E : T.G.edgeSet := ⟨s(v, w), h⟩
    have hdepth : edgeDepth T E = depth w :=
      (edgeDepth_mk T v w).trans (max_eq_right hlt.le)
    have hY := hYm E v fun F hF => by
      have hh := edgeDepth_le T hF
      exact ⟨fun heq => (not_le_of_gt hlt) (by rwa [heq, hdepth] at hh),
        hh.trans (hdepth.symm ▸ hlt.le)⟩
    have hY0 : ∀ᵐ ω ∂P, Y v ω ≠ 0 := hdetall.mono fun ω hω =>
      path_mulVec_ne_zero T (fun F hF => hω ⟨F, hF⟩) he0 v
    have hl := indep_log_norm_leftBrownian hd hS hΩ hne hG₀ β _ (hpast E)
      (hAlaw E) (hbase E) hY hY0
    have hprod (ω : Ω) : A E ω *ᵥ Y v ω = Y w ω := by
      unfold Y
      rw [edgeProduct_concat T h (path_concat_of_depth_lt T h hlt), mulVec_mulVec]
    have hEq : (fun ω => Real.log (euclidNorm (A E ω *ᵥ Y v ω) / euclidNorm (Y v ω))) = ξ E :=
      funext fun ω => by rw [hprod ω, hξeq hlt]
    rw [hEq, Real.coe_toNNReal _ (T.len_nonneg E E.property)] at hl
    exact hl
  have horient : ∀ E : T.G.edgeSet, ∃ v w : T.V, E.val = s(v, w) ∧ depth v < depth w :=
    exists_depth_lt_of_mem_edgeSet T
  have hi (E : T.G.edgeSet) :
      Indep (MeasurableSpace.comap (ξ E) inferInstance) (past E) P ∧
      HasLaw (ξ E) (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * T.len E)
        (Real.toNNReal (β ^ 2 * tensorB d σS2 * T.len E))) P := by
    obtain ⟨v, w, hE, hlt⟩ := horient E
    have ha : s(v, w) ∈ T.G.edgeSet := hE ▸ E.property
    have hE' : E = ⟨s(v, w), ha⟩ := Subtype.ext hE
    rw [hE']
    exact hstep ha hlt
  have hle (F E : T.G.edgeSet) (hne : F ≠ E) (hr : edgeDepth T F ≤ edgeDepth T E) :
      MeasurableSpace.comap (ξ F) inferInstance ≤ past E := by
    obtain ⟨v, w, hF, hlt⟩ := horient F
    have ha : s(v, w) ∈ T.G.edgeSet := hF ▸ F.property
    have ha' : T.G.Adj v w := ha
    have hp := path_concat_of_depth_lt T ha' hlt
    have hdepth : edgeDepth T F = depth w := by
      rw [hF, edgeDepth_mk, max_eq_right hlt.le]
    have hprev (J : T.G.edgeSet) (hJ : J.val ∈ (T.path v).edges) :
        J ≠ E ∧ edgeDepth T J ≤ edgeDepth T E := by
      have hh := (edgeDepth_le T hJ).trans_lt hlt
      rw [← hdepth] at hh
      exact ⟨fun heq => (not_lt_of_ge hr) (heq ▸ hh), hh.le.trans hr⟩
    have hnext (J : T.G.edgeSet) (hJ : J.val ∈ (T.path w).edges) :
        J ≠ E ∧ edgeDepth T J ≤ edgeDepth T E := by
      rw [hp, Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hJ
      rcases hJ with hJ | hJ
      · exact hprev J hJ
      · have : J = F := Subtype.ext (hJ.trans hF.symm)
        simpa only [this] using And.intro hne hr
    apply measurable_iff_comap_le.mp
    have hfun : ξ F = fun ω => Real.log (len w ω / len v ω) := funext fun ω => by
      rw [hF, hξeq hlt]
    rw [hfun]
    exact Real.measurable_log.comp
      ((hnorm.comp (hYm E w hnext)).div (hnorm.comp (hYm E v hprev)))
  refine ⟨ξ, iIndepFun_of_rank (fun E : T.G.edgeSet => edgeDepth T E) past
    (fun E => (hi E).1) hle, fun E hE => (hi ⟨E, hE⟩).2, ?_⟩
  intro v
  filter_upwards [hAall, hdetall] with ω heq hω
  have hpos (u : T.V) : 0 < euclidNorm (Y u ω) :=
    euclidNorm_pos (path_mulVec_ne_zero T (fun F hF => hω ⟨F, hF⟩) he0 u)
  have heqv : T.edgeProduct (fun E => Ξ E ω) v = T.edgeProduct (fun E => A E ω) v :=
    edgeProduct_congr T fun E hE => heq ⟨E, (T.path v).edges_subset_edgeSet hE⟩
  rw [heqv]
  refine ⟨hpos v, ?_⟩
  change L v ω = _
  apply path_induction T (fun u => L u ω = ∑ E ∈ (T.path u).edges.toFinset, ξ E ω) _ _ v
  · have h := T.path_eq_of_isPath (Walk.IsPath.nil (G := T.G) (u := T.root))
    simp [L, len, Y, RootedMetricTree.edgeProduct, h, euclidNorm, he]
  · intro a b hab hp ih
    have hlt : depth a < depth b := by
      change (T.path a).length < (T.path b).length
      rw [hp, Walk.length_concat]
      omega
    have hn : s(a, b) ∉ (T.path a).edges := by
      have h := (T.path_isPath b).isTrail.edges_nodup
      rw [hp, Walk.edges_concat, List.nodup_concat] at h
      exact h.1
    rw [hp, Walk.edges_concat, List.concat_eq_append, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton,
      Finset.sum_insert (by simpa only [List.mem_toFinset] using hn), hξeq hlt, ← ih]
    have hp0 (u : T.V) : len u ω ≠ 0 := (hpos u).ne'
    rw [Real.log_div (hp0 b) (hp0 a)]
    change L b ω = L b ω - L a ω + L a ω
    ring

end MatrixChaos.Cascade2
