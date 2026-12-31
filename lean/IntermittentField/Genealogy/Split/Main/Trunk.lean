module

public import IntermittentField.Genealogy.Config.Glue
public import IntermittentField.Genealogy.Split.Basic
public import IntermittentField.Genealogy.Split.Main.Point
import IntermittentField.Genealogy.Split.Main.Pi0
import IntermittentField.Genealogy.Split.Main.Classes

/-! # The trunk identity for the class data (`06:70`, (e.gen.trunk))

`gnsplit_trunk` applied to the classes `ι` of the continuing marks and one more class `none` for all ending marks
(the one-vertex tree `gnsplitPoint`). -/

public section

open MatrixChaos MeasureTheory ProbabilityTheory Homogenization Filter

namespace IntermittentField

variable {k : ℕ} {ι : Type}

/-- The probability spaces of the classes, with `Unit` for the ending marks. -/
@[expose] def gnsplitΩ (Ω : ι → Type) : Option ι → Type := fun o ↦ Option.elim o Unit Ω

instance gnsplitΩ.instMeasurableSpace {Ω : ι → Type} [∀ c, MeasurableSpace (Ω c)] (o : Option ι) :
    MeasurableSpace (gnsplitΩ Ω o) :=
  match o with
  | none => (inferInstance : MeasurableSpace Unit)
  | some c => (inferInstance : MeasurableSpace (Ω c))

/-- The laws of the classes, the point mass for the ending marks. -/
@[expose] noncomputable def gnsplitPr {Ω : ι → Type} [∀ c, MeasurableSpace (Ω c)] (P : ∀ c, Measure (Ω c)) :
    ∀ o, Measure (gnsplitΩ Ω o)
  | none => Measure.dirac ()
  | some c => P c

instance gnsplitPr.instProb {Ω : ι → Type} [∀ c, MeasurableSpace (Ω c)] (P : ∀ c, Measure (Ω c))
    [∀ c, IsProbabilityMeasure (P c)] (o : Option ι) : IsProbabilityMeasure (gnsplitPr P o) :=
  match o with
  | none => (inferInstance : IsProbabilityMeasure (Measure.dirac ()))
  | some c => (inferInstance : IsProbabilityMeasure (P c))

/-- The class trees with `k` marks: the tree `T c` with the marks `mk c`, and the one-vertex tree for `none`. -/
@[expose] def gnsplitOptT {j : ι → ℕ} (T : ∀ c, RootedMetricTree (j c)) (mk : ∀ c, Fin k → (T c).V) :
    Option ι → RootedMetricTree k
  | none => gnsplitPoint k
  | some c => ⟨(T c).V, (T c).finite, (T c).G, (T c).isTree, (T c).root, (T c).len, (T c).len_nonneg, mk c⟩

/-- The edge matrices of the class trees (`1` for the one-vertex tree). -/
@[expose] noncomputable def gnsplitOptΞ {d : ℕ} {j : ι → ℕ} {Ω : ι → Type} (T : ∀ c, RootedMetricTree (j c))
    (mk : ∀ c, Fin k → (T c).V) (Ξ : ∀ c, Sym2 (T c).V → Ω c → Mat d) :
    ∀ o, Sym2 (gnsplitOptT T mk o).V → gnsplitΩ Ω o → Mat d
  | none => fun _ _ ↦ 1
  | some c => Ξ c

open scoped ENNReal NNReal BoundedContinuousFunction

/-- **The trunk identity for the class data** (`06:70`): the limit law `π₀` of the continuing marks (the product of
the class laws, `Id` at the ending marks) satisfies `π₀ ⊗ P₀ ∘ (A, X₀) ↦ A · X₀ = law of (𝐅^{T₁}(v_i))`. -/
theorem gnsplit_pi0_trunk {d k k' : ℕ} (hd : 2 ≤ d) (e : Fin k' → Fin k) (he : Function.Injective e)
    [Fintype ι] (cl : Fin k' → ι) {j : ι → ℕ} (mem : ∀ c, Fin (j c) → Fin k')
    (hmem : ∀ c a, cl (mem c a) = c) (hinj : ∀ c, Function.Injective (mem c))
    (hsurj : ∀ i, ∃ a, mem (cl i) a = i) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (lam : Fin k → Fin k → ℝ) {ls : ℝ} (hls : 0 ≤ ls)
    (hend : ∀ i, i ∉ Set.range e → ∀ j, lam i j = ls ∧ lam j i = ls)
    (hsep : ∀ a b, cl a ≠ cl b → lam (e a) (e b) = ls) (T : ∀ c, RootedMetricTree (j c))
    (hT : ∀ c a, (T c).height a = lam (e (mem c a)) (e (mem c a)) - ls)
    (hT₂ : ∀ c a b, (T c).branchHeight a b = lam (e (mem c a)) (e (mem c b)) - ls)
    {Ω : ι → Type} [∀ c, MeasurableSpace (Ω c)] {P : ∀ c, Measure (Ω c)} [∀ c, IsProbabilityMeasure (P c)]
    {Ξ : ∀ c, Sym2 (T c).V → Ω c → Mat d}
    (hΞ : ∀ c, IsEdgeFamily (T c) (P c) (Ξ c) P₀ (brownianSL hG₀)) {T₁ : RootedMetricTree k}
    (hh : T₁.height = fun i ↦ lam i i) (hb : T₁.branchHeight = lam) {Ω₁ : Type} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {Ξ₁ : Sym2 T₁.V → Ω₁ → Mat d}
    (hΞ₁ : IsEdgeFamily T₁ P₁ Ξ₁ P₀ (brownianSL hG₀)) :
    ∃ π₀ : Measure (Fin k → Mat d), IsProbabilityMeasure π₀ ∧ (∀ i, i ∉ Set.range e → ∀ᵐ x ∂π₀, x i = 1) ∧
      (∀ F : ∀ c, (Fin (j c) → Mat d) →ᵇ ℝ, ∫ x, ∏ c, F c (fun a ↦ x (e (mem c a))) ∂π₀ =
        ∏ c, ∫ ω, F c (fun a ↦ (T c).edgeProduct (fun E ↦ Ξ c E ω) ((T c).mark a)) ∂P c) ∧
      (π₀.prod P₀).map (fun p i ↦ p.1 i * brownianSL hG₀ ls.toNNReal p.2) =
        P₁.map fun ω i ↦ T₁.edgeProduct (fun E ↦ Ξ₁ E ω) (T₁.mark i) := by
  classical
  set mk : ∀ c, Fin k → (T c).V := fun c ↦ Function.extend (fun b ↦ e (mem c b)) (T c).mark
    (fun _ ↦ (T c).root) with hmkd
  have hmk : ∀ c b, mk c (e (mem c b)) = (T c).mark b := fun c b ↦
    (he.comp (hinj c)).extend_apply _ _ b
  let cl' : Fin k → Option ι := fun i ↦ if h : ∃ a, e a = i then some (cl h.choose) else none
  have hcl'e : ∀ a, cl' (e a) = some (cl a) := fun a ↦ by
    have h : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [cl', h, dite_true, he h.choose_spec]
  have hcl'n : ∀ i, i ∉ Set.range e → cl' i = none := fun i hi ↦ by
    have h : ¬ ∃ a', e a' = i := fun ⟨a, ha⟩ ↦ hi ⟨a, ha⟩
    simp [cl', h]
  have hrep : ∀ a, ∃ c b, a = mem c b := fun a ↦ by
    obtain ⟨b, hb⟩ := hsurj a
    exact ⟨cl a, b, hb.symm⟩
  have hnone : gnsplitOptT T mk none = gnsplitPoint k := rfl
  have hHt : ∀ c b, (gnsplitOptT T mk (some c)).height (e (mem c b)) = (T c).height b := fun c b ↦ by
    unfold RootedMetricTree.height
    have : (gnsplitOptT T mk (some c)).mark (e (mem c b)) = (T c).mark b := hmk c b
    rw [this]
    rfl
  have hBr : ∀ c b b', (gnsplitOptT T mk (some c)).branchHeight (e (mem c b)) (e (mem c b')) =
      (T c).branchHeight b b' := fun c b b' ↦ by
    unfold RootedMetricTree.branchHeight
    have h1 : (gnsplitOptT T mk (some c)).mark (e (mem c b)) = (T c).mark b := hmk c b
    have h2 : (gnsplitOptT T mk (some c)).mark (e (mem c b')) = (T c).mark b' := hmk c b'
    rw [h1, h2]
    rfl
  have hT' : ∀ i, (gnsplitOptT T mk (cl' i)).height i = lam i i - ls := fun i ↦ by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨c, b, rfl⟩ := hrep a
      rw [hcl'e, hmem, hHt, hT]
    · rw [hcl'n i hi, hnone, gnsplitPoint_height, (hend i hi i).1]
      ring
  have hT₂' : ∀ i j, cl' j = cl' i → (gnsplitOptT T mk (cl' i)).branchHeight i j = lam i j - ls := by
    intro i j hij
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨c, b, rfl⟩ := hrep a
      rw [hcl'e, hmem] at hij ⊢
      by_cases hj : j ∈ Set.range e
      · obtain ⟨a', rfl⟩ := hj
        obtain ⟨c', b', rfl⟩ := hrep a'
        rw [hcl'e, hmem] at hij
        obtain rfl : c' = c := Option.some.inj hij
        rw [hBr, hT₂]
      · rw [hcl'n j hj] at hij
        exact absurd hij (by simp)
    · rw [hcl'n i hi, hnone, gnsplitPoint_branchHeight, (hend i hi j).1]
      ring
  have hsep' : ∀ i j, cl' i ≠ cl' j → lam i j = ls := by
    intro i j hij
    by_cases hi : i ∈ Set.range e
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        obtain ⟨a', rfl⟩ := hj
        rw [hcl'e, hcl'e] at hij
        exact hsep a a' fun h ↦ hij (by rw [h])
      · exact (hend j hj i).2
    · exact (hend i hi j).1
  have hΞ' : ∀ o, IsEdgeFamily (gnsplitOptT T mk o) (gnsplitPr P o) (gnsplitOptΞ T mk Ξ o) P₀
      (brownianSL hG₀) := fun o ↦ by
    cases o with
    | none => exact gnsplitPoint_isEdgeFamily k _ _ _
    | some c => exact ⟨(hΞ c).indep, (hΞ c).law⟩
  have hid := gnsplit_trunk (gnsplitOptT T mk) hd hG₀ cl' hls hsep' hT' hT₂' hΞ' hh hb hΞ₁
  let Φ : (∀ o, gnsplitΩ Ω o) → Fin k → Mat d := fun ω i ↦
    (gnsplitOptT T mk (cl' i)).edgeProduct (fun E ↦ gnsplitOptΞ T mk Ξ (cl' i) E (ω (cl' i)))
      ((gnsplitOptT T mk (cl' i)).mark i)
  have hΦe : ∀ ω c b, Φ ω (e (mem c b)) =
      (T c).edgeProduct (fun E ↦ Ξ c E (ω (some c))) ((T c).mark b) := fun ω c b ↦ by
    show (gnsplitOptT T mk (cl' (e (mem c b)))).edgeProduct _ _ = _
    rw [hcl'e, hmem]
    show (T c).edgeProduct (fun E ↦ Ξ c E (ω (some c))) (mk c (e (mem c b))) = _
    rw [hmk]
  have hΦn : ∀ ω i, i ∉ Set.range e → Φ ω i = 1 := fun ω i hi ↦ by
    show (gnsplitOptT T mk (cl' i)).edgeProduct _ _ = _
    rw [hcl'n i hi]
    exact gnsplitPoint_edgeProduct k _ _
  have hΦm : AEMeasurable Φ (Measure.pi (gnsplitPr P)) := by
    refine aemeasurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨c, b, rfl⟩ := hrep a
      simp only [hΦe]
      exact (gnsplit_aemeasurable_edgeProduct (T c) (P := P c) (Ξ := Ξ c)
        (fun E hE ↦ (hΞ c).law E hE |>.aemeasurable_fst) ((T c).mark b)).comp_quasiMeasurePreserving
        (measurePreserving_eval (gnsplitPr P) (some c)).quasiMeasurePreserving
    · simp only [hΦn _ i hi]
      exact aemeasurable_const
  have : IsProbabilityMeasure ((Measure.pi (gnsplitPr P)).map Φ) :=
    ((Measure.isProbabilityMeasure_map_iff hΦm).2 inferInstance)
  refine ⟨(Measure.pi (gnsplitPr P)).map Φ, this, fun i hi ↦ ?_, fun F ↦ ?_, ?_⟩
  · exact (ae_map_iff hΦm ((measurableSet_singleton (1 : Mat d)).preimage (measurable_pi_apply i))).2 <|
      Eventually.of_forall fun ω ↦ hΦn ω i hi
  · have hcm : Continuous fun x : Fin k → Mat d ↦ ∏ c, F c (fun a ↦ x (e (mem c a))) :=
      continuous_finsetProd _ fun c _ ↦ (F c).continuous.comp
        (continuous_pi fun a ↦ continuous_apply (e (mem c a)))
    rw [integral_map hΦm hcm.aestronglyMeasurable]
    simp only [hΦe]
    have key := integral_fintype_prod_eq_prod (μ := gnsplitPr P) (𝕜 := ℝ)
      (fun o ↦ match o with
        | none => fun _ ↦ (1 : ℝ)
        | some c => fun y ↦ F c (fun a ↦ (T c).edgeProduct (fun E ↦ Ξ c E y) ((T c).mark a)))
    simp only [Fintype.prod_option] at key
    simp at key
    exact key
  · have : SecondCountableTopology (Mat d) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    have hX : AEMeasurable (brownianSL hG₀ ls.toNNReal) P₀ := AEEqFun.aemeasurable _
    have hψ : AEMeasurable (fun (p : (Fin k → Mat d) × Ω₀) i ↦ p.1 i * brownianSL hG₀ ls.toNNReal p.2)
        ((Measure.map Φ (Measure.pi (gnsplitPr P))).prod P₀) := by
      refine aemeasurable_pi_iff.2 fun i ↦ ?_
      have h1 : AEMeasurable (fun p : (Fin k → Mat d) × Ω₀ ↦ p.1 i)
          ((Measure.map Φ (Measure.pi (gnsplitPr P))).prod P₀) :=
        ((measurable_pi_apply i).comp measurable_fst).aemeasurable
      have h2 : AEMeasurable (fun p : (Fin k → Mat d) × Ω₀ ↦ brownianSL hG₀ ls.toNNReal p.2)
          ((Measure.map Φ (Measure.pi (gnsplitPr P))).prod P₀) :=
        hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (continuous_mul (M := Mat d)).measurable.comp_aemeasurable (h1.prodMk h2)
    have e1 : Measure.map Φ (Measure.pi (gnsplitPr P)) = Measure.map (hΦm.mk Φ) (Measure.pi (gnsplitPr P)) :=
      Measure.map_congr hΦm.ae_eq_mk
    have e2 : (Measure.map Φ (Measure.pi (gnsplitPr P))).prod P₀ =
        ((Measure.pi (gnsplitPr P)).prod P₀).map (Prod.map (hΦm.mk Φ) id) := by
      rw [e1]
      conv_lhs => rw [← Measure.map_id (μ := P₀)]
      exact Measure.map_prod_map _ _ hΦm.measurable_mk measurable_id
    rw [e2] at hψ ⊢
    rw [hψ.map_map_of_aemeasurable ((hΦm.measurable_mk.prodMap measurable_id).aemeasurable)]
    refine Eq.trans ?_ hid.map_eq
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hΦm.ae_eq_mk] with p hp
    funext i
    show hΦm.mk Φ p.1 i * _ = Φ p.1 i * _
    rw [← congrFun hp i]
    rfl

end IntermittentField
