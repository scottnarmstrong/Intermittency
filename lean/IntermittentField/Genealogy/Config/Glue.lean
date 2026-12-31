module

public import IntermittentField.Genealogy.Config.Trunk
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.brownianSL
import Mathlib.Probability.Independence.InfinitePi
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Frozen.identDistrib_edgeProduct_brownianSL
import MatrixChaos.Tree.Comb.Paths

/-! # The trunk identity (e.gen.trunk, 06:70)

Heights, branch heights and edge lists of the glued tree `gnsplitTree` (`Trunk.lean`), and the law
identity `gnsplit_trunk`: for the marked tree `T₁` with numbers `λ_ij`, the tuple
`(𝐅^{T₁}(v_i))_i` has the law of `A · X₀`, where `A` has the law `⊗_c π^{T_c}` (independent
edge families of the class trees on the product space `∏_c Ω c`, the marks of the class `c` being
the `i` with `cl i = c`; an ending mark is a class of its own, with a class tree of height `0`) and
`X₀ = 𝐅_{ls}` is independent of `A`. The route is the glued tree (a trunk edge of length `ls`, the
class trees hung at its top by edges of length `0`), the independence of its edge matrices on the
product space (`gnsplit_iIndepFun_Z`), and `identDistrib_edgeProduct_brownianSL`. -/

public section

open SimpleGraph MatrixChaos

namespace IntermittentField

section GlueEdges

variable {κ : Type} [Finite κ] {k : ℕ} (T : κ → RootedMetricTree k) (cl : Fin k → κ) (ls : ℝ)
  (hls : 0 ≤ ls)

/-- The edges on the root path of a vertex of the class tree `T c`: the trunk edge, the zero edge
to the root of `T c`, and the images of the edges of the class path. -/
theorem gnsplit_mem_edges_glue (c : κ) (v : (T c).V) (e : Sym2 (gnsplitTree T cl ls hls).V) :
    e ∈ ((gnsplitTree T cl ls hls).path (gnsplitEmb T c v)).edges ↔
      e = s(none, some none) ∨ e = s(some none, gnsplitEmb T c (T c).root) ∨
        ∃ E ∈ ((T c).path v).edges, e = Sym2.map (gnsplitEmb T c) E := by
  have hs := gnsplit_step_glue T cl ls hls
  have hp : (gnsplitTree T cl ls hls).path none = Walk.nil :=
    (gnsplitTree T cl ls hls).path_eq_of_isPath (Walk.IsPath.nil (G := gnsplitG T))
  have hp0 : ((T c).path (T c).root).edges = [] := by
    simp [(T c).path_eq_of_isPath (Walk.IsPath.nil (G := (T c).G) (u := (T c).root))]
  induction h : ((T c).path v).length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rw [gnsplit_edges_step hs (gnsplit_ne_root T cl ls hls _)]
    by_cases hv : v = (T c).root
    · subst hv
      rw [gnsplitP_root, gnsplit_edges_step hs (v := some none) (gnsplit_ne_root T cl ls hls none),
        gnsplitP_top, hp, hp0]
      simp
    · rw [gnsplitP_emb T hv, gnsplit_edges_step gnsplit_step_par hv]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
        Sym2.map_mk]
      have ih' := ih _ (h ▸ gnsplit_length_par T hv) (gnsplitPar (T c) v) rfl
      simp only [gnsplitEmb] at *
      constructor
      · rintro (hA | hF)
        · rcases ih'.mp hA with h | h | h
          exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
        · exact Or.inr (Or.inr (Or.inr hF))
      · rintro (h | h | h | hF)
        exacts [Or.inl (ih'.mpr (Or.inl h)), Or.inl (ih'.mpr (Or.inr (Or.inl h))),
          Or.inl (ih'.mpr (Or.inr (Or.inr h))), Or.inr hF]

omit [Finite κ] in
private theorem gnsplit_emb_inj {c c' : κ} {v : (T c).V} {v' : (T c').V}
    (h : gnsplitEmb T c v = gnsplitEmb T c' v') : c = c' :=
  (Sigma.mk.inj (Option.some.inj (Option.some.inj h))).1

omit [Finite κ] in
private theorem gnsplit_emb_inj' (c : κ) : Function.Injective (gnsplitEmb T c) := fun v v' h => by
  have := Sigma.mk.inj (Option.some.inj (Option.some.inj h))
  exact eq_of_heq this.2

omit [Finite κ] in
/-- A zero edge or an edge of the copy of `T c` determines `c`. -/
private theorem gnsplit_cls_unique {c c' : κ} {e : Sym2 (GnsplitV T)}
    (h : e = s(some none, gnsplitEmb T c (T c).root) ∨ ∃ E, e = Sym2.map (gnsplitEmb T c) E)
    (h' : e = s(some none, gnsplitEmb T c' (T c').root) ∨ ∃ E, e = Sym2.map (gnsplitEmb T c') E) :
    c = c' := by
  have mem : ∀ {c : κ} {e : Sym2 (GnsplitV T)},
      (e = s(some none, gnsplitEmb T c (T c).root) ∨ ∃ E, e = Sym2.map (gnsplitEmb T c) E) →
      (∃ x ∈ e, ∃ v, x = gnsplitEmb T c v) ∧
        ∀ x ∈ e, x = some none ∨ ∃ v, x = gnsplitEmb T c v := by
    rintro c e (rfl | ⟨E, rfl⟩)
    · refine ⟨⟨_, Sym2.mem_mk_right _ _, _, rfl⟩, fun x hx => ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      exacts [Or.inl rfl, Or.inr ⟨_, rfl⟩]
    · induction E using Sym2.ind with
      | h a b =>
        refine ⟨⟨_, Sym2.mem_mk_left _ _, a, rfl⟩, fun x hx => ?_⟩
        obtain ⟨y, -, rfl⟩ := Sym2.mem_map.mp hx
        exact Or.inr ⟨y, rfl⟩
  obtain ⟨⟨x, hx, v, rfl⟩, -⟩ := mem h
  rcases (mem h').2 _ hx with h2 | ⟨v', hv'⟩
  · exact absurd h2 (by simp [gnsplitEmb])
  · exact gnsplit_emb_inj T hv'



/-- The root path of the trunk top contains only the trunk edge. -/
private theorem gnsplit_mem_edges_top (e : Sym2 (gnsplitTree T cl ls hls).V) :
    e ∈ ((gnsplitTree T cl ls hls).path (some none)).edges ↔ e = s(none, some none) := by
  have hp : (gnsplitTree T cl ls hls).path none = Walk.nil :=
    (gnsplitTree T cl ls hls).path_eq_of_isPath (Walk.IsPath.nil (G := gnsplitG T))
  rw [gnsplit_edges_step (gnsplit_step_glue T cl ls hls) (gnsplit_ne_root T cl ls hls none),
    gnsplitP_top, hp]
  simp

private theorem gnsplit_mark_eq (i : Fin k) {c : κ} (h : cl i = c) :
    (gnsplitTree T cl ls hls).mark i = gnsplitEmb T c ((T c).mark i) := by
  subst h; rfl

/-- Marks in different classes have branch height `ls`. -/
theorem gnsplit_branchHeight_glue_ne {i j : Fin k} (h : cl i ≠ cl j) :
    (gnsplitTree T cl ls hls).branchHeight i j = ls := by
  rw [gnsplit_branchHeight_eq i j (a := some none), gnsplit_ht_top]
  intro e
  rw [gnsplit_mem_edges_top, gnsplit_mark_eq T cl ls hls i rfl, gnsplit_mark_eq T cl ls hls j rfl,
    gnsplit_mem_edges_glue, gnsplit_mem_edges_glue]
  constructor
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  · rintro ⟨h1 | h1 | ⟨E, -, h1⟩, h2 | h2 | ⟨E', -, h2⟩⟩
    · exact h1
    · exact h1
    · exact h1
    · exact h2
    · exact (h (gnsplit_cls_unique T (Or.inl h1) (Or.inl h2))).elim
    · exact (h (gnsplit_cls_unique T (Or.inl h1) (Or.inr ⟨E', h2⟩))).elim
    · exact h2
    · exact (h (gnsplit_cls_unique T (Or.inr ⟨E, h1⟩) (Or.inl h2))).elim
    · exact (h (gnsplit_cls_unique T (Or.inr ⟨E, h1⟩) (Or.inr ⟨E', h2⟩))).elim

/-- Marks in the same class: the trunk length plus the branch height in the class tree. -/
theorem gnsplit_branchHeight_glue_same {i j : Fin k} {c : κ} (hi : cl i = c) (hj : cl j = c) :
    (gnsplitTree T cl ls hls).branchHeight i j = ls + (T c).branchHeight i j := by
  obtain ⟨a, -, ha⟩ := RootedMetricTree.exists_commonAncestor (T c) ((T c).mark i) ((T c).mark j)
  have hc := gnsplit_branchHeight_eq (T := T c) i j (a := a) ha
  rw [hc, ← gnsplit_ht_glue T cl ls hls c a]
  refine gnsplit_branchHeight_eq (T := gnsplitTree T cl ls hls) i j (a := gnsplitEmb T c a)
    fun e => ?_
  rw [gnsplit_mark_eq T cl ls hls i hi, gnsplit_mark_eq T cl ls hls j hj,
    gnsplit_mem_edges_glue, gnsplit_mem_edges_glue, gnsplit_mem_edges_glue]
  constructor
  · rintro (h | h | ⟨E, hE, rfl⟩)
    · exact ⟨Or.inl h, Or.inl h⟩
    · exact ⟨Or.inr (Or.inl h), Or.inr (Or.inl h)⟩
    · obtain ⟨h1, h2⟩ := (ha E).mp hE
      exact ⟨Or.inr (Or.inr ⟨E, h1, rfl⟩), Or.inr (Or.inr ⟨E, h2, rfl⟩)⟩
  · rintro ⟨h1 | h1 | ⟨E, hE, h1⟩, h2 | h2 | ⟨E', hE', h2⟩⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨E, (ha E).mpr ⟨hE, by
      rw [Sym2.map.injective (gnsplit_emb_inj' T c) (h1.symm.trans h2)]
      exact hE'⟩, h1⟩)

/-- The heights of the marks of the glued tree. -/
theorem gnsplit_height_glue (i : Fin k) :
    (gnsplitTree T cl ls hls).height i = ls + (T (cl i)).height i := by
  rw [gnsplit_height_eq, gnsplit_height_eq, gnsplit_mark_eq T cl ls hls i rfl,
    gnsplit_ht_glue]

end GlueEdges

section Independence

open MeasureTheory ProbabilityTheory

variable {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}

/-- A family independent after adding constants: indices outside the range of `ψ` carry
constant functions. -/
theorem gnsplit_iIndepFun_const {ι' : Type*} [IsProbabilityMeasure μ] {ψ : ι' → ι}
    (hψ : Function.Injective ψ) {f : ι → Ω → β} {b : ι → β}
    (hf : ∀ x, x ∉ Set.range ψ → f x = fun _ => b x) (h : iIndepFun (fun i => f (ψ i)) μ) :
    iIndepFun f μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hb : ∀ x ∈ S, x ∉ Set.range ψ → b x ∈ sets x
  · have hpre : ∀ x ∈ S, x ∉ Set.range ψ → f x ⁻¹' sets x = Set.univ := by
      intro x hx hxr
      rw [hf x hxr]
      exact Set.eq_univ_of_forall fun ω => hb x hx hxr
    have h1 : ⋂ x ∈ S, f x ⁻¹' sets x =
        ⋂ i ∈ S.preimage ψ hψ.injOn, f (ψ i) ⁻¹' sets (ψ i) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_preimage]
      refine ⟨fun hω i hi => hω _ hi, fun hω x hx => ?_⟩
      by_cases hxr : x ∈ Set.range ψ
      · obtain ⟨i, rfl⟩ := hxr
        exact hω i hx
      · have := hpre x hx hxr
        rw [Set.eq_univ_iff_forall] at this
        exact this ω
    rw [h1, h.measure_inter_preimage_eq_mul (S.preimage ψ hψ.injOn) (fun i hi => hsets _ (Finset.mem_preimage.mp hi))]
    have himg : (S.preimage ψ hψ.injOn).image ψ ⊆ S := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_preimage.mp hi
    rw [← Finset.prod_subset himg, Finset.prod_image fun _ _ _ _ h => hψ h]
    intro x hx hxn
    have hxr : x ∉ Set.range ψ := fun ⟨i, hi⟩ =>
      hxn (Finset.mem_image.mpr ⟨i, Finset.mem_preimage.mpr (hi ▸ hx), hi⟩)
    rw [hpre x hx hxr, measure_univ]
  · obtain ⟨x, hx, hxr, hbx⟩ : ∃ x ∈ S, x ∉ Set.range ψ ∧ b x ∉ sets x := by
      by_contra hcon
      exact hb fun x hx hxr => by_contra fun hbx => hcon ⟨x, hx, hxr, hbx⟩
    have hempty : f x ⁻¹' sets x = ∅ := by
      rw [hf x hxr]
      exact Set.eq_empty_of_forall_notMem fun ω hω => hbx hω
    rw [Finset.prod_eq_zero hx (by rw [hempty, measure_empty])]
    refine measure_mono_null (fun ω hω => ?_) (measure_empty (μ := μ))
    have := Set.mem_iInter₂.mp hω x hx
    rw [hempty] at this
    exact this

/-- Independence is transported by measure-preserving maps. -/
theorem gnsplit_iIndepFun_comp {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {g : Ω → Ω'}
    (hg : MeasurePreserving g μ μ') {f : ι → Ω' → β} (hfm : ∀ i, Measurable (f i))
    (h : iIndepFun f μ') : iIndepFun (fun i ω => f i (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hs
  have hm : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) := fun i hi => hfm i (hs i hi)
  have := h S hs
  calc μ (⋂ i ∈ S, (fun ω => f i (g ω)) ⁻¹' sets i)
      = μ (g ⁻¹' ⋂ i ∈ S, f i ⁻¹' sets i) := congrArg μ (by ext ω; simp)
    _ = μ' (⋂ i ∈ S, f i ⁻¹' sets i) :=
        hg.measure_preimage (Finset.measurableSet_biInter S hm).nullMeasurableSet
    _ = ∏ i ∈ S, μ' (f i ⁻¹' sets i) := h S hs
    _ = ∏ i ∈ S, μ ((fun ω => f i (g ω)) ⁻¹' sets i) :=
        Finset.prod_congr rfl fun i hi => (hg.measure_preimage (hm i hi).nullMeasurableSet).symm

/-- Adding one more independent variable on a second factor. -/
theorem gnsplit_iIndepFun_option {Ω₂ : Type*} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₂] {F : ι → Ω → β} (hF : iIndepFun F μ)
    (V : Ω₂ → β) :
    iIndepFun (fun (o : Option ι) (p : Ω × Ω₂) => o.elim (V p.2) fun i => F i p.1)
      (μ.prod μ₂) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have hnone' : (fun p : Ω × Ω₂ => V p.2) ⁻¹' sets none = Set.univ ×ˢ (V ⁻¹' sets none) := by
    ext; simp
  have hsome' : ∀ i, (fun p : Ω × Ω₂ => F i p.1) ⁻¹' sets (some i) =
      (F i ⁻¹' sets (some i)) ×ˢ Set.univ := fun i => by ext; simp
  have hset : ⋂ x ∈ S, (fun p : Ω × Ω₂ => x.elim (V p.2) fun i => F i p.1) ⁻¹' sets x =
      (⋂ i ∈ S.eraseNone, F i ⁻¹' sets (some i)) ×ˢ
        (if none ∈ S then V ⁻¹' sets none else Set.univ) := by
    ext ⟨a, b⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Finset.mem_eraseNone]
    constructor
    · intro h
      refine ⟨fun i hi => h (some i) hi, ?_⟩
      by_cases hn : none ∈ S
      · simpa [hn] using h none hn
      · simp [hn]
    · rintro ⟨h1, h2⟩ (_ | i) hx
      · simpa [hx] using h2
      · exact h1 i hx
  rw [hset, Measure.prod_prod,
    hF.measure_inter_preimage_eq_mul _ (fun i hi => hs _ (Finset.mem_eraseNone.mp hi))]
  by_cases hn : none ∈ S
  · have hS : S = Finset.insertNone S.eraseNone := by
      rw [Finset.insertNone_eraseNone]
      exact (Finset.insert_eq_of_mem hn).symm
    conv_rhs => rw [hS, Finset.prod_insertNone]
    simp [hn, hnone', hsome', Measure.prod_prod, mul_comm]
  · have hS : S = S.eraseNone.map Function.Embedding.some := by
      rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
    conv_rhs => rw [hS, Finset.prod_map]
    simp [hn, hsome', Measure.prod_prod]


end Independence

section Law

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal

variable {d : ℕ}

/-- `Id` at time `0`: `brownianSL` at time zero is the identity almost surely. -/
theorem gnsplit_brownianSL_zero {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) :
    brownianSL hG₀ 0 =ᵐ[P₀] fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let one : Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ := AEEqFun.const Ω₀ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hone : one =ᵐ[P₀] fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) := AEEqFun.coeFn_const Ω₀ _
  have hE : ∀ n ω, eulerProductRight G₀ 0 (2 ^ n) ω = 1 := fun n ω => by
    simp [eulerProductRight, meshIncrement]
  have hT : TendstoInL2 P₀ (fun n : ℕ => eulerProductRight G₀ 0 (2 ^ n)) atTop one := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have h1 : (fun ω => one ω i j) =ᵐ[P₀] fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
        hone.mono fun ω h => by simp [h]
      exact MemLp.ae_eq h1.symm (memLp_const _)
    · refine tendsto_const_nhds.congr fun n => ?_
      symm
      rw [eLpNorm_congr_ae (g := 0)]
      · simp
      · filter_upwards [hone] with ω h
        simp [hE, h]
  have := (brownianSL_spec hG₀ 0).2 one hT
  rw [← this]
  exact hone

/-- Composition with a measure-preserving map. -/
theorem gnsplit_identDistrib_comp {Ω₁ Ω₂ Ω₃ γ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] [MeasurableSpace γ] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {μ₃ : Measure Ω₃} {g : Ω₁ → Ω₂} (hg : MeasurePreserving g μ₁ μ₂) {f : Ω₂ → γ}
    {f' : Ω₃ → γ} (h : IdentDistrib f f' μ₂ μ₃) : IdentDistrib (f ∘ g) f' μ₁ μ₃ where
  aemeasurable_fst := h.aemeasurable_fst.comp_quasiMeasurePreserving hg.quasiMeasurePreserving
  aemeasurable_snd := h.aemeasurable_snd
  map_eq := by
    rw [← h.map_eq, ← hg.map_eq, AEMeasurable.map_map_of_aemeasurable
      (hg.map_eq ▸ h.aemeasurable_fst) hg.measurable.aemeasurable]

end Law

section Main

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

variable {κ : Type} [Fintype κ] {k d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
  [IsProbabilityMeasure P₀] (T : κ → RootedMetricTree k) {Ω : κ → Type}
  [∀ c, MeasurableSpace (Ω c)] {P : ∀ c, Measure (Ω c)} [∀ c, IsProbabilityMeasure (P c)]

open Classical in
/-- The random matrix attached to a vertex of the glued tree: `1` at the root of the glued tree
and of each class tree, `X₀` for the trunk, and the edge matrix to the parent in a class tree. -/
noncomputable def gnsplitZ (Ξ : ∀ c, Sym2 (T c).V → Ω c → Matrix (Fin d) (Fin d) ℝ)
    (X₀ : Ω₀ → Matrix (Fin d) (Fin d) ℝ) : GnsplitV T → (∀ c, Ω c) × Ω₀ → Matrix (Fin d) (Fin d) ℝ
  | none, _ => 1
  | some none, p => X₀ p.2
  | some (some ⟨c, v⟩), p => if v = (T c).root then 1 else Ξ c s(gnsplitPar (T c) v, v) (p.1 c)

omit [Fintype κ] [∀ c, MeasurableSpace (Ω c)] [∀ c, IsProbabilityMeasure (P c)] in
private theorem gnsplit_edge_inj {c : κ} :
    Function.Injective fun v : {v : (T c).V // v ≠ (T c).root} =>
      (⟨s(gnsplitPar (T c) v.1, v.1), ((T c).G.mem_edgeSet).2 (gnsplit_step_par v.1 v.2).1⟩ :
        (T c).G.edgeSet) := by
  intro v v' h
  have h := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact Subtype.ext h
  · exfalso
    have a := gnsplit_length_par T v.2
    have b := gnsplit_length_par T v'.2
    rw [h1] at a
    rw [← h2] at b
    omega


/-- The matrices of the vertices of the glued tree are independent on the product space. -/
theorem gnsplit_iIndepFun_Z {Ξ : ∀ c, Sym2 (T c).V → Ω c → Matrix (Fin d) (Fin d) ℝ}
    {Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ}
    (hΞ : ∀ c, IsEdgeFamily (T c) (P c) (Ξ c) P₀ Y) (hm : ∀ c E, Measurable (Ξ c E))
    {X₀ : Ω₀ → Matrix (Fin d) (Fin d) ℝ} :
    iIndepFun (gnsplitZ T Ξ X₀) ((Measure.pi P).prod P₀) := by
  classical
  have hcls : ∀ c, iIndepFun (fun v : {v : (T c).V // v ≠ (T c).root} =>
      fun ω : ∀ c, Ω c => Ξ c s(gnsplitPar (T c) v.1, v.1) (ω c)) (Measure.pi P) := fun c =>
    gnsplit_iIndepFun_comp (measurePreserving_eval P c) (fun v => hm c _)
      ((hΞ c).indep.precomp (gnsplit_edge_inj T))
  have hA := iIndepFun_uncurry (P := Measure.pi P)
    (X := fun c (v : {v : (T c).V // v ≠ (T c).root}) (ω : ∀ c, Ω c) =>
      Ξ c s(gnsplitPar (T c) v.1, v.1) (ω c))
    (fun c v => (hm c _).comp (measurable_pi_apply c))
    (iIndepFun_pi (μ := P) (X := fun c (ω : Ω c) (v : {v : (T c).V // v ≠ (T c).root}) =>
      Ξ c s(gnsplitPar (T c) v.1, v.1) ω)
      fun c => (measurable_pi_iff.2 fun v => hm c _).aemeasurable) hcls
  have hB := gnsplit_iIndepFun_option (μ₂ := P₀) hA X₀
  let ψ : Option (Σ c, {v : (T c).V // v ≠ (T c).root}) → GnsplitV T :=
    fun o => o.elim (some none) fun j => some (some ⟨j.1, j.2.1⟩)
  have hψ : Function.Injective ψ := by
    rintro (_ | ⟨c, v, hv⟩) (_ | ⟨c', v', hv'⟩) h
    · rfl
    · simp [ψ] at h
    · simp [ψ] at h
    · obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (Option.some.inj h))
      cases eq_of_heq hh
      rfl
  refine gnsplit_iIndepFun_const hψ (b := fun _ => 1) ?_ ?_
  · rintro (_ | _ | ⟨c, v⟩) hx
    · funext p; rfl
    · exact absurd ⟨none, rfl⟩ hx
    · by_cases hv : v = (T c).root
      · funext p; simp [gnsplitZ, hv]
      · exact absurd ⟨some ⟨c, v, hv⟩, rfl⟩ hx
  · convert hB using 2 with o p
    rcases o with _ | ⟨c, v, hv⟩
    · rfl
    · funext p
      change gnsplitZ T Ξ X₀ (some (some ⟨c, v⟩)) p = _
      simp [gnsplitZ, hv]


omit [Fintype κ] [∀ c, MeasurableSpace (Ω c)] [∀ c, IsProbabilityMeasure (P c)] in
private theorem gnsplit_edge_cases {E : Sym2 (GnsplitV T)} (hE : E ∈ (gnsplitG T).edgeSet) :
    ∃ w, E = s(gnsplitParent T w, some w) := by
  induction E using Sym2.ind with
  | h a b =>
    have hE' : (gnsplitG T).Adj a b := hE
    change (∃ w, b = some w ∧ gnsplitParent T w = a) ∨
      (∃ w, a = some w ∧ gnsplitParent T w = b) at hE'
    rcases hE' with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
    · exact ⟨w, rfl⟩
    · exact ⟨w, Sym2.eq_swap⟩

open Classical in
/-- The independent edge matrices of the glued tree: those of the vertex at the child end. -/
noncomputable def gnsplitXi (cl : Fin k → κ) (ls : ℝ) (hls : 0 ≤ ls)
    (Ξ : ∀ c, Sym2 (T c).V → Ω c → Matrix (Fin d) (Fin d) ℝ) (X₀ : Ω₀ → Matrix (Fin d) (Fin d) ℝ)
    (E : Sym2 (gnsplitTree T cl ls hls).V) : (∀ c, Ω c) × Ω₀ → Matrix (Fin d) (Fin d) ℝ :=
  gnsplitZ T Ξ X₀ (gnsplitChild T E)


/-- The glued tree carries the edge family `gnsplitXi`. -/
theorem gnsplit_isEdgeFamily {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (cl : Fin k → κ) {ls : ℝ} (hls : 0 ≤ ls)
    {Ξ : ∀ c, Sym2 (T c).V → Ω c → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : ∀ c, IsEdgeFamily (T c) (P c) (Ξ c) P₀ (brownianSL hG₀))
    (hm : ∀ c E, Measurable (Ξ c E)) :
    IsEdgeFamily (gnsplitTree T cl ls hls) ((Measure.pi P).prod P₀)
      (gnsplitXi T cl ls hls Ξ (brownianSL hG₀ ls.toNNReal)) P₀ (brownianSL hG₀) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (gnsplit_iIndepFun_Z T hΞ hm).precomp
      (g := fun E : (gnsplitTree T cl ls hls).G.edgeSet => gnsplitChild T E.1) ?_
    rintro ⟨E, hE⟩ ⟨E', hE'⟩ h
    obtain ⟨w, rfl⟩ := gnsplit_edge_cases T hE
    obtain ⟨w', rfl⟩ := gnsplit_edge_cases T hE'
    change gnsplitChild T _ = gnsplitChild T _ at h
    rw [gnsplitChild_edge, gnsplitChild_edge] at h
    cases Option.some.inj h
    rfl
  · intro E hE
    obtain ⟨w, rfl⟩ := gnsplit_edge_cases T hE
    have hlen := gnsplit_len_glue T cl ls hls (some w) (by simp)
    change (gnsplitTree T cl ls hls).len s(gnsplitParent T w, some w) = _ at hlen
    rw [hlen]
    have hX : gnsplitXi T cl ls hls Ξ (brownianSL hG₀ ls.toNNReal) s(gnsplitParent T w, some w) =
        gnsplitZ T Ξ (brownianSL hG₀ ls.toNNReal) (some w) := by
      simp only [gnsplitXi, gnsplitChild_edge]
    rw [hX]
    rcases w with _ | ⟨c, v⟩
    · exact gnsplit_identDistrib_comp (measurePreserving_snd (μ := Measure.pi P) (ν := P₀))
        (IdentDistrib.refl (brownianSL hG₀ ls.toNNReal).aemeasurable)
    · by_cases hv : v = (T c).root
      · subst hv
        have h0 := gnsplit_brownianSL_zero hG₀
        have hZ : gnsplitZ T Ξ (brownianSL hG₀ ls.toNNReal) (some (some ⟨c, (T c).root⟩)) =
            fun _ => 1 := by
          funext p
          simp [gnsplitZ]
        simp only [gnsplitLen, ite_true, Real.toNNReal_zero]
        rw [hZ]
        refine ⟨aemeasurable_const, (brownianSL hG₀ 0).aemeasurable, ?_⟩
        rw [Measure.map_const, Measure.map_congr h0, Measure.map_const]
        simp
      · have := (hΞ c).law s(gnsplitPar (T c) v, v)
          (((T c).G.mem_edgeSet).2 (gnsplit_step_par v hv).1)
        simp only [gnsplitLen, hv, ite_false]
        have := gnsplit_identDistrib_comp (g := fun p : (∀ c, Ω c) × Ω₀ => p.1 c)
          ((measurePreserving_eval P c).comp (measurePreserving_fst (μ := Measure.pi P) (ν := P₀))) this
        have hZ : gnsplitZ T Ξ (brownianSL hG₀ ls.toNNReal) (some (some ⟨c, v⟩)) =
            fun p => Ξ c s(gnsplitPar (T c) v, v) (p.1 c) := by
          funext p
          simp [gnsplitZ, hv]
        rw [hZ]
        exact this


omit [Fintype κ] [∀ c, MeasurableSpace (Ω c)] [∀ c, IsProbabilityMeasure (P c)]
  [IsProbabilityMeasure P₀] in
/-- A measurable almost-sure modification of an edge family is an edge family. -/
private theorem gnsplit_edgeFamily_measurable {m : ℕ} {R : RootedMetricTree m} {Ω₁ : Type*}
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {Ξ : Sym2 R.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    {Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ} (h : IsEdgeFamily R P₁ Ξ P₀ Y) :
    ∃ Ξ' : Sym2 R.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ, (∀ E, Measurable (Ξ' E)) ∧
      (∀ E ∈ R.G.edgeSet, Ξ' E =ᵐ[P₁] Ξ E) ∧ IsEdgeFamily R P₁ Ξ' P₀ Y := by
  classical
  let Ξ' : Sym2 R.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ := fun E =>
    if hE : E ∈ R.G.edgeSet then (h.law E hE).aemeasurable_fst.mk (Ξ E) else fun _ => 0
  have hm : ∀ E, Measurable (Ξ' E) := fun E => by
    by_cases hE : E ∈ R.G.edgeSet
    · simpa only [Ξ', hE, ↓reduceDIte] using (h.law E hE).aemeasurable_fst.measurable_mk
    · simp only [Ξ', hE, ↓reduceDIte]
      exact measurable_const
  have hae : ∀ E ∈ R.G.edgeSet, Ξ' E =ᵐ[P₁] Ξ E := fun E hE => by
    simp only [Ξ', hE, ↓reduceDIte]
    exact (h.law E hE).aemeasurable_fst.ae_eq_mk.symm
  refine ⟨Ξ', hm, hae, ⟨?_, fun E hE => ?_⟩⟩
  · exact (iIndepFun_congr fun E : R.G.edgeSet => (hae E E.2).symm).1 h.indep
  · exact (IdentDistrib.of_ae_eq (hm E).aemeasurable (hae E hE)).trans (h.law E hE)

omit [Fintype κ] [∀ c, MeasurableSpace (Ω c)] [∀ c, IsProbabilityMeasure (P c)] in
private theorem gnsplit_edgeProduct_congr (R : RootedMetricTree k)
    {A B : Sym2 R.V → Matrix (Fin d) (Fin d) ℝ} (h : ∀ E ∈ R.G.edgeSet, A E = B E) (v : R.V) :
    R.edgeProduct A v = R.edgeProduct B v := by
  unfold RootedMetricTree.edgeProduct
  congr 1
  refine List.map_congr_left fun E hE => h E ?_
  exact (R.path v).edges_subset_edgeSet (List.mem_reverse.mp hE)


/-- **The trunk identity (e.gen.trunk), 06:70.** The marks of the tree `T₁` with heights `λ_i`
and branch heights `λ_{ij}` have the law of `A · X₀`: `A` is the tuple of the class trees `T c`
with heights `λ_i - ls` and branch heights `λ_{ij} - ls` (one independent edge family `Ξ c` on
`P c` for each class `c`; the marks of a class are those `i` with `cl i = c`), and `X₀ = 𝐅_{ls}`
is independent of `A`. The marks of different classes branch at height `ls`. -/
theorem gnsplit_trunk (hd : 2 ≤ d) {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (cl : Fin k → κ) {lam : Fin k → Fin k → ℝ}
    {ls : ℝ} (hls : 0 ≤ ls) (hsep : ∀ i j, cl i ≠ cl j → lam i j = ls)
    (hT : ∀ i, (T (cl i)).height i = lam i i - ls)
    (hT₂ : ∀ i j, cl j = cl i → (T (cl i)).branchHeight i j = lam i j - ls)
    {Ξ : ∀ c, Sym2 (T c).V → Ω c → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : ∀ c, IsEdgeFamily (T c) (P c) (Ξ c) P₀ (brownianSL hG₀))
    {T₁ : RootedMetricTree k} (hh : T₁.height = fun i => lam i i) (hb : T₁.branchHeight = lam)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ₁ : Sym2 T₁.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ₁ : IsEdgeFamily T₁ P₁ Ξ₁ P₀ (brownianSL hG₀)) :
    IdentDistrib (fun (p : (∀ c, Ω c) × Ω₀) i =>
        (T (cl i)).edgeProduct (fun E => Ξ (cl i) E (p.1 (cl i))) ((T (cl i)).mark i) *
          brownianSL hG₀ ls.toNNReal p.2)
      (fun ω i => T₁.edgeProduct (fun E => Ξ₁ E ω) (T₁.mark i)) ((Measure.pi P).prod P₀) P₁ := by
  classical
  choose Ξ' hm' hae hΞ' using fun c => gnsplit_edgeFamily_measurable (hΞ c)
  have hh' : (gnsplitTree T cl ls hls).height = T₁.height := by
    funext i
    rw [gnsplit_height_glue, hT i, hh]
    ring
  have hb' : (gnsplitTree T cl ls hls).branchHeight = T₁.branchHeight := by
    funext i j
    rw [hb]
    by_cases hc : cl i = cl j
    · rw [gnsplit_branchHeight_glue_same T cl ls hls (c := cl i) rfl hc.symm, hT₂ i j hc.symm]
      ring
    · rw [gnsplit_branchHeight_glue_ne T cl ls hls hc, hsep i j hc]
  have hglue := identDistrib_edgeProduct_brownianSL hd hG₀ hh' hb'
    (gnsplit_isEdgeFamily T hG₀ cl hls hΞ' hm') hΞ₁
  have htup : (fun (p : (∀ c, Ω c) × Ω₀) i =>
      (gnsplitTree T cl ls hls).edgeProduct
        (fun E => gnsplitXi T cl ls hls Ξ' (brownianSL hG₀ ls.toNNReal) E p)
        ((gnsplitTree T cl ls hls).mark i)) = fun p i =>
      (T (cl i)).edgeProduct (fun E => Ξ' (cl i) E (p.1 (cl i))) ((T (cl i)).mark i) *
        brownianSL hG₀ ls.toNNReal p.2 := by
    funext p i
    rw [gnsplit_mark_eq T cl ls hls i rfl]
    have hA : ∀ c v, v ≠ (T c).root →
        gnsplitXi T cl ls hls Ξ' (brownianSL hG₀ ls.toNNReal)
          s(gnsplitP T (gnsplitEmb T c v), gnsplitEmb T c v) p = Ξ' c s(gnsplitPar (T c) v, v) (p.1 c) := by
      intro c v hv
      have h1 : gnsplitChild T s(gnsplitP T (gnsplitEmb T c v), gnsplitEmb T c v) =
          gnsplitEmb T c v := gnsplitChild_edge T (some ⟨c, v⟩)
      show gnsplitZ T Ξ' _ (gnsplitChild T _) p = _
      rw [h1]
      simp [gnsplitZ, hv]
    have hB : ∀ c, gnsplitXi T cl ls hls Ξ' (brownianSL hG₀ ls.toNNReal)
        s(some none, gnsplitEmb T c (T c).root) p = 1 := by
      intro c
      have h1 := gnsplitChild_edge T (some ⟨c, (T c).root⟩)
      rw [show gnsplitParent T (some ⟨c, (T c).root⟩) = some none from gnsplitP_root T c] at h1
      show gnsplitZ T Ξ' _ (gnsplitChild T _) p = _
      rw [h1]
      simp [gnsplitZ]
    rw [gnsplit_edgeProduct_glue T cl ls hls (fun E => gnsplitXi T cl ls hls Ξ'
      (brownianSL hG₀ ls.toNNReal) E p) (fun c E => Ξ' c E (p.1 c)) hA hB (cl i)]
    congr 1
  rw [htup] at hglue
  have hc : ∀ c, ∀ᵐ ω ∂P c, ∀ E ∈ (T c).G.edgeSet, Ξ' c E ω = Ξ c E ω := fun c => by
    have : Finite (T c).V := (T c).finite
    exact (ae_ball_iff (Set.toFinite _).countable).2 fun E hE => hae c E hE
  have hpi : ∀ᵐ p ∂(Measure.pi P).prod P₀, ∀ c, ∀ E ∈ (T c).G.edgeSet,
      Ξ' c E (p.1 c) = Ξ c E (p.1 c) := ae_all_iff.2 fun c =>
    ((measurePreserving_eval P c).comp
      (measurePreserving_fst (μ := Measure.pi P) (ν := P₀))).quasiMeasurePreserving.ae (hc c)
  have heq : (fun (p : (∀ c, Ω c) × Ω₀) i =>
      (T (cl i)).edgeProduct (fun E => Ξ' (cl i) E (p.1 (cl i))) ((T (cl i)).mark i) *
        brownianSL hG₀ ls.toNNReal p.2) =ᵐ[(Measure.pi P).prod P₀] fun p i =>
      (T (cl i)).edgeProduct (fun E => Ξ (cl i) E (p.1 (cl i))) ((T (cl i)).mark i) *
        brownianSL hG₀ ls.toNNReal p.2 := by
    filter_upwards [hpi] with p hp
    funext i
    rw [gnsplit_edgeProduct_congr (T (cl i)) (fun E hE => hp (cl i) E hE)]
  exact (IdentDistrib.of_ae_eq hglue.aemeasurable_fst heq).symm.trans hglue

end Main

end IntermittentField
