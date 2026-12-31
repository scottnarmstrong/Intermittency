module

public import MatrixChaos.Common.FieldLaw.Freezing
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! # Jointly measurable random fields: freezing and laws of integral functionals

A random field is a map `W : Ω → S → E` whose uncurried form is jointly measurable; typically
`S = ℝᵈ` and `E` is a space of matrices. `Matrix (Fin d) (Fin d) ℝ` has no automatic
`StandardBorelSpace` instance: apply the lemmas with
`(E := Fin d → Fin d → ℝ) (mE := MeasurableSpace.pi)`, which is the same type with the same
σ-algebra.

* `exists_measurable_prod_ae_eq`: if every `W(·, x)` is `𝓦`-measurable, then `W` agrees
  `P ⊗ μ`-a.e. with a field which is jointly `𝓦 ⊗ mS`-measurable.
* `condExp_integral_field_indep_eq` (freezing): conditioning on `𝓖` a functional of
  `∫ k(ω, x, W(ω, x)) dμ(x)`, with `k` depending on `ω` through `𝓖` only and `W` independent of `𝓖`,
  amounts to averaging over `W`. `lintegral_integral_field_indep_eq` and
  `ae_integrable_integral_field_indep` are the companions which give integrability.
* `identDistrib_integral_field`: fields with the same law have identically distributed integral
  functionals. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos

variable {Ω Ω' S E F G : Type*} {mS : MeasurableSpace S} {mE : MeasurableSpace E}

/-- The real-valued, bounded case of `exists_measurable_prod_ae_eq`, with finite measures. -/
private theorem fieldLaw_condExp_prod_ae_eq {𝓦 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (h𝓦 : 𝓦 ≤ mΩ) {ν : Measure S} [IsFiniteMeasure ν] {f : Ω × S → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C)
    (hsec : ∀ x, Measurable[𝓦] fun ω => f (ω, x)) :
    f =ᵐ[P.prod ν] (P.prod ν)[f | 𝓦.prod mS] := by
  have hle : 𝓦.prod mS ≤ (inferInstance : MeasurableSpace (Ω × S)) :=
    sup_le_sup (MeasurableSpace.comap_mono h𝓦) le_rfl
  set g := (P.prod ν)[f | 𝓦.prod mS] with hg_def
  have hfi : Integrable f (P.prod ν) := .of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hgi : Integrable g (P.prod ν) := integrable_condExp
  have hg𝓦 : StronglyMeasurable[𝓦.prod mS] g := stronglyMeasurable_condExp
  -- it suffices that `f` and `g` have the same integral over every measurable rectangle
  have hrect : ∀ (A : Set Ω) (B : Set S), MeasurableSet A → MeasurableSet B →
      ∫ p in A ×ˢ B, f p ∂P.prod ν = ∫ p in A ×ˢ B, g p ∂P.prod ν := by
    intro A B hA hB
    set φ : Ω → ℝ := P[A.indicator (fun _ => (1 : ℝ)) | 𝓦] with hφ
    have hφ𝓦 : StronglyMeasurable[𝓦] φ := stronglyMeasurable_condExp
    have h1i : Integrable (A.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator hA
    have hφb : ∀ᵐ ω ∂P, ‖φ ω‖ ≤ 1 := by
      refine ae_bdd_norm_condExp_of_ae_bdd_norm (R := 1) (.of_forall fun ω => ?_)
      by_cases h : ω ∈ A <;> simp [h]
    -- the projection property, section by section
    have hproj : ∀ u : Ω → ℝ, StronglyMeasurable[𝓦] u → Integrable u P →
        ∫ ω in A, u ω ∂P = ∫ ω, φ ω * u ω ∂P := by
      intro u hu hui
      have hmul : (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * u ω) = A.indicator u := by
        funext ω
        by_cases h : ω ∈ A <;> simp [h]
      have hpull : P[A.indicator (fun _ => (1 : ℝ)) * u | 𝓦] =ᵐ[P] φ * u := by
        refine condExp_mul_of_stronglyMeasurable_right hu ?_ h1i
        have : A.indicator (fun _ => (1 : ℝ)) * u = A.indicator u := hmul
        rw [this]
        exact hui.indicator hA
      rw [← integral_indicator hA, ← hmul]
      exact (integral_condExp h𝓦).symm.trans (integral_congr_ae hpull)
    have key : ∀ u : Ω × S → ℝ, Integrable u (P.prod ν) →
        (∀ᵐ x ∂ν, Integrable (fun ω => u (ω, x)) P) →
        (∀ x, StronglyMeasurable[𝓦] fun ω => u (ω, x)) →
        ∫ p in A ×ˢ B, u p ∂P.prod ν = ∫ p in Prod.snd ⁻¹' B, φ p.1 * u p ∂P.prod ν := by
      intro u hu husec hu𝓦
      have hφu : Integrable (fun p => φ p.1 * u p) (P.prod ν) :=
        hu.bdd_mul (c := 1) (hφ𝓦.mono h𝓦).aestronglyMeasurable.comp_fst
          (Measure.quasiMeasurePreserving_fst.ae hφb)
      have huAB : IntegrableOn u (A ×ˢ B) (P.prod ν) := hu.integrableOn
      have hφuB : IntegrableOn (fun p => φ p.1 * u p) (Set.univ ×ˢ B) (P.prod ν) :=
        hφu.integrableOn
      rw [show Prod.snd ⁻¹' B = (Set.univ : Set Ω) ×ˢ B by rw [Set.univ_prod],
        ← Measure.prod_restrict, integral_prod_symm, ← Measure.prod_restrict,
        integral_prod_symm, Measure.restrict_univ]
      · refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae husec] with x hx using hproj _ (hu𝓦 x) hx
      · rw [Measure.prod_restrict]
        exact hφuB
      · rw [Measure.prod_restrict]
        exact huAB
    have hgsec : ∀ x, StronglyMeasurable[𝓦] fun ω => g (ω, x) := fun x =>
      hg𝓦.comp_measurable (@measurable_prodMk_right Ω S 𝓦 mS x)
    rw [key f hfi (.of_forall fun x => .of_bound ((hsec x).mono h𝓦 le_rfl).aestronglyMeasurable C
        (.of_forall fun ω => hC (ω, x))) fun x => (hsec x).stronglyMeasurable,
      key g hgi hgi.prod_left_ae hgsec]
    have hB' : MeasurableSet[𝓦.prod mS] (Prod.snd ⁻¹' B : Set (Ω × S)) :=
      @measurable_snd Ω S 𝓦 mS B hB
    have hφfst : StronglyMeasurable[𝓦.prod mS] fun p : Ω × S => φ p.1 :=
      hφ𝓦.comp_measurable (@measurable_fst Ω S 𝓦 mS)
    have hφf : Integrable ((fun p : Ω × S => φ p.1) * f) (P.prod ν) :=
      hfi.bdd_mul (c := 1) (hφ𝓦.mono h𝓦).aestronglyMeasurable.comp_fst
        (Measure.quasiMeasurePreserving_fst.ae hφb)
    refine (setIntegral_condExp hle hφf hB').symm.trans (setIntegral_congr_ae (hle _ hB') ?_)
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hφfst hφf hfi] with p hp _
    exact hp
  refine (ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => hfi.integrableOn)
    (fun s _ _ => hgi.integrableOn) fun s hs _ => ?_)
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm
    isPiSystem_prod with
  | empty => simp
  | basic t ht =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ht
    exact hrect A B hA hB
  | compl t ht ih =>
    have huniv : ∫ p, f p ∂P.prod ν = ∫ p, g p ∂P.prod ν := (integral_condExp hle).symm
    rw [setIntegral_compl ht hfi, setIntegral_compl ht hgi, ih (measure_lt_top _ _), huniv]
  | iUnion t hd ht ih =>
    rw [integral_iUnion ht hd hfi.integrableOn, integral_iUnion ht hd hgi.integrableOn]
    exact tsum_congr fun i => ih i (measure_lt_top _ _)

/-- **Jointly measurable versions.** Let `W` be a jointly measurable random field whose values
`W(·, x)` are all measurable for the sub-σ-algebra `𝓦`. Then there is a field `V` which is jointly
measurable for `𝓦 ⊗ mS` and equals `W` at `μ`-a.e. point, for a.e. `ω`. (If `W(·, x)` is only a.e.
equal to a `𝓦`-measurable map, enlarge `𝓦` by the null sets, see
`measurable_sup_nullSets_of_ae_eq`.) -/
theorem exists_measurable_prod_ae_eq [StandardBorelSpace E] {𝓦 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (h𝓦 : 𝓦 ≤ mΩ) (μ : Measure S) [SFinite μ] {W : Ω → S → E}
    (hW : Measurable (Function.uncurry W)) (hsec : ∀ x, Measurable[𝓦] fun ω => W ω x) :
    ∃ V : Ω → S → E, Measurable[𝓦.prod mS] (Function.uncurry V) ∧
      ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, V ω x = W ω x := by
  cases isEmpty_or_nonempty E
  · refine ⟨W, fun s _ => ?_, .of_forall fun _ => .of_forall fun _ => rfl⟩
    have : Function.uncurry W ⁻¹' s = ∅ :=
      Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim (Function.uncurry W p)
    rw [this]
    exact @MeasurableSet.empty _ (𝓦.prod mS)
  -- embed `E` into a bounded subset of `ℝ`
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real E
  set j : E → ℝ := fun w => Real.arctan (e w) with hj
  have hje : MeasurableEmbedding j :=
    (Real.continuous_arctan.measurableEmbedding Real.arctan_injective).comp he
  set f : Ω × S → ℝ := fun p => j (W p.1 p.2) with hf
  have hfm : Measurable f := hje.measurable.comp hW
  have hfb : ∀ p, ‖f p‖ ≤ Real.pi / 2 := fun p =>
    abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hfae := fieldLaw_condExp_prod_ae_eq (P := P) h𝓦 (ν := μ.toFinite) hfm hfb
    fun x => hje.measurable.comp (hsec x)
  set g := (P.prod μ.toFinite)[f | 𝓦.prod mS] with hg
  have hgm : Measurable[𝓦.prod mS] g := stronglyMeasurable_condExp.measurable
  refine ⟨fun ω x => hje.invFun (g (ω, x)), hje.measurable_invFun.comp hgm, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hfae] with ω hω
  rw [ae_toFinite] at hω
  filter_upwards [hω] with x hx
  rw [← hx]
  exact hje.leftInverse_invFun (W ω x)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The field `W` can be replaced, in the integrals `∫ k(ω, x, W(ω', x)) dμ(x)`, by one which is
jointly measurable with respect to `σ(W)`. -/
private theorem fieldLaw_exists_integral_eq [StandardBorelSpace E] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {𝓖 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P]
    {W : Ω → S → E} (hW : Measurable (Function.uncurry W)) (μ : Measure S) [SFinite μ]
    {k : Ω × S × E → F} (hk : Measurable[𝓖.prod (mS.prod mE)] k) :
    ∃ I : Ω × Ω → F,
      StronglyMeasurable[𝓖.prod (MeasurableSpace.comap W inferInstance)] I ∧
      ∀ᵐ ω' ∂P, ∀ ω, I (ω, ω') = ∫ x, k (ω, x, W ω' x) ∂μ := by
  have hWm : Measurable W := .of_eval fun x => hW.comp measurable_prodMk_right
  set 𝓦 : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance with h𝓦def
  obtain ⟨V, hVm, hVW⟩ := exists_measurable_prod_ae_eq (P := P) (𝓦 := 𝓦) hWm.comap_le μ hW
    fun x => (measurable_pi_apply x).comp (comap_measurable W)
  refine ⟨fun q => ∫ x, k (q.1, x, V q.2 x) ∂μ, ?_, ?_⟩
  · have h1 : @Measurable ((Ω × Ω) × S) Ω ((𝓖.prod 𝓦).prod mS) 𝓖 fun r => r.1.1 :=
      (@measurable_fst Ω Ω 𝓖 𝓦).comp (@measurable_fst (Ω × Ω) S (𝓖.prod 𝓦) mS)
    have h2 : @Measurable ((Ω × Ω) × S) (Ω × S) ((𝓖.prod 𝓦).prod mS) (𝓦.prod mS)
        fun r => (r.1.2, r.2) :=
      @Measurable.prodMk _ _ _ _ 𝓦 mS _ _
        ((@measurable_snd Ω Ω 𝓖 𝓦).comp (@measurable_fst (Ω × Ω) S (𝓖.prod 𝓦) mS))
        (@measurable_snd (Ω × Ω) S (𝓖.prod 𝓦) mS)
    have h3 : Measurable[(𝓖.prod 𝓦).prod mS] fun r : (Ω × Ω) × S =>
        k (r.1.1, r.2, V r.1.2 r.2) :=
      hk.comp (@Measurable.prodMk _ _ _ _ 𝓖 (mS.prod mE) _ _ h1
        ((@measurable_snd (Ω × Ω) S (𝓖.prod 𝓦) mS).prodMk (hVm.comp h2)))
    exact @StronglyMeasurable.integral_prod_right' (Ω × Ω) S F (𝓖.prod 𝓦) mS μ _ _ _ _
      h3.stronglyMeasurable
  · filter_upwards [hVW] with ω' hω' ω
    exact integral_congr_ae (hω'.mono fun x hx => by simp only [hx])

/-- **Freezing lemma for random fields.** Let `W` be a jointly measurable random field independent
of `𝓖`, let `k(ω, x, w)` be `𝓖 ⊗ mS ⊗ mE`-measurable and `Φ(ω, r)` be `𝓖 ⊗ mF`-measurable. Then
`E[Φ(ω, ∫ k(ω, x, W(ω, x)) dμ x) | 𝓖]` is `E' Φ(ω, ∫ k(ω, x, W(ω', x)) dμ x)`, the average over
`ω'` with `ω` frozen. -/
theorem condExp_integral_field_indep_eq [StandardBorelSpace E] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {𝓖 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΩ) {W : Ω → S → E}
    (hW : Measurable (Function.uncurry W))
    (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓖 P) (μ : Measure S) [SFinite μ]
    {k : Ω × S × E → F} (hk : Measurable[𝓖.prod (mS.prod mE)] k) {Φ : Ω × F → G}
    (hΦ : Measurable[𝓖.prod inferInstance] Φ)
    (hint : Integrable (fun ω => Φ (ω, ∫ x, k (ω, x, W ω x) ∂μ)) P) :
    P[fun ω => Φ (ω, ∫ x, k (ω, x, W ω x) ∂μ) | 𝓖] =ᵐ[P]
      fun ω => ∫ ω', Φ (ω, ∫ x, k (ω, x, W ω' x) ∂μ) ∂P := by
  have hWm : Measurable W := .of_eval fun x => hW.comp measurable_prodMk_right
  obtain ⟨I, hIm, hI⟩ := fieldLaw_exists_integral_eq (𝓖 := 𝓖) (P := P) hW μ hk
  set 𝓦 : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance with h𝓦def
  have hg : Measurable[𝓖.prod 𝓦] fun q : Ω × Ω => Φ (q.1, I q) :=
    hΦ.comp ((@measurable_fst Ω Ω 𝓖 𝓦).prodMk hIm.measurable)
  have hdiag : (fun ω => Φ (ω, ∫ x, k (ω, x, W ω x) ∂μ)) =ᵐ[P] fun ω => Φ (ω, I (ω, ω)) :=
    hI.mono fun ω hω => by simp only [hω ω]
  have hid : @Measurable Ω Ω mΩ 𝓦 id := measurable_id'' hWm.comap_le
  have hidind : Indep (MeasurableSpace.comap id 𝓦) 𝓖 P := by
    have h : MeasurableSpace.comap id 𝓦 = 𝓦 := MeasurableSpace.comap_id
    rw [h]
    exact hind
  have key := condExp_comp_indep_eq (α := Ω) (β := Ω) (mα := 𝓖) (mβ := 𝓦) (𝓖 := 𝓖) (mΩ := mΩ)
    (P := P)     (Y := id) (W := id) (h := fun q => Φ (q.1, I q)) h𝓖 measurable_id hid
    hidind hg (hint.congr hdiag)
  refine ((condExp_congr_ae hdiag).trans key).trans (.of_forall fun ω => integral_congr_ae ?_)
  exact hI.mono fun ω' hω' => by simp only [id, hω' ω]

/-- Tonelli form of the freezing lemma for random fields. No integrability of `Φ` is needed. -/
theorem lintegral_integral_field_indep_eq [StandardBorelSpace E] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {𝓖 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΩ) {W : Ω → S → E}
    (hW : Measurable (Function.uncurry W))
    (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓖 P) (μ : Measure S) [SFinite μ]
    {k : Ω × S × E → F} (hk : Measurable[𝓖.prod (mS.prod mE)] k) {Φ : Ω × F → ℝ≥0∞}
    (hΦ : Measurable[𝓖.prod inferInstance] Φ) :
    ∫⁻ ω, Φ (ω, ∫ x, k (ω, x, W ω x) ∂μ) ∂P =
      ∫⁻ ω, ∫⁻ ω', Φ (ω, ∫ x, k (ω, x, W ω' x) ∂μ) ∂P ∂P := by
  have hWm : Measurable W := .of_eval fun x => hW.comp measurable_prodMk_right
  obtain ⟨I, hIm, hI⟩ := fieldLaw_exists_integral_eq (𝓖 := 𝓖) (P := P) hW μ hk
  set 𝓦 : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance with h𝓦def
  have hg : Measurable[𝓖.prod 𝓦] fun q : Ω × Ω => Φ (q.1, I q) :=
    hΦ.comp ((@measurable_fst Ω Ω 𝓖 𝓦).prodMk hIm.measurable)
  have hid : @Measurable Ω Ω mΩ 𝓦 id := measurable_id'' hWm.comap_le
  have hidind : Indep (MeasurableSpace.comap id 𝓦) 𝓖 P := by
    have h : MeasurableSpace.comap id 𝓦 = 𝓦 := MeasurableSpace.comap_id
    rw [h]
    exact hind
  have key := lintegral_comp_indep_eq (α := Ω) (β := Ω) (mα := 𝓖) (mβ := 𝓦) (𝓖 := 𝓖) (mΩ := mΩ)
    (P := P)     (Y := id) (W := id) (h := fun q => Φ (q.1, I q)) h𝓖 measurable_id hid
    hidind hg
  refine (lintegral_congr_ae (hI.mono fun ω hω => ?_)).trans
    (key.trans (lintegral_congr fun ω => lintegral_congr_ae (hI.mono fun ω' hω' => ?_)))
  · simp only [id, hω ω]
  · simp only [id, hω' ω]

/-- In the setting of the freezing lemma for fields, if the functional is integrable then for a.e.
`ω` the frozen functional is integrable. -/
theorem ae_integrable_integral_field_indep [StandardBorelSpace E] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {𝓖 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΩ) {W : Ω → S → E}
    (hW : Measurable (Function.uncurry W))
    (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓖 P) (μ : Measure S) [SFinite μ]
    {k : Ω × S × E → F} (hk : Measurable[𝓖.prod (mS.prod mE)] k) {Φ : Ω × F → G}
    (hΦ : Measurable[𝓖.prod inferInstance] Φ)
    (hint : Integrable (fun ω => Φ (ω, ∫ x, k (ω, x, W ω x) ∂μ)) P) :
    ∀ᵐ ω ∂P, Integrable (fun ω' => Φ (ω, ∫ x, k (ω, x, W ω' x) ∂μ)) P := by
  have hWm : Measurable W := .of_eval fun x => hW.comp measurable_prodMk_right
  obtain ⟨I, hIm, hI⟩ := fieldLaw_exists_integral_eq (𝓖 := 𝓖) (P := P) hW μ hk
  set 𝓦 : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance with h𝓦def
  have hg : Measurable[𝓖.prod 𝓦] fun q : Ω × Ω => Φ (q.1, I q) :=
    hΦ.comp ((@measurable_fst Ω Ω 𝓖 𝓦).prodMk hIm.measurable)
  have hdiag : (fun ω => Φ (ω, ∫ x, k (ω, x, W ω x) ∂μ)) =ᵐ[P] fun ω => Φ (ω, I (ω, ω)) :=
    hI.mono fun ω hω => by simp only [hω ω]
  have hid : @Measurable Ω Ω mΩ 𝓦 id := measurable_id'' hWm.comap_le
  have hidind : Indep (MeasurableSpace.comap id 𝓦) 𝓖 P := by
    have h : MeasurableSpace.comap id 𝓦 = 𝓦 := MeasurableSpace.comap_id
    rw [h]
    exact hind
  have key := ae_integrable_comp_indep (α := Ω) (β := Ω) (mα := 𝓖) (mβ := 𝓦) (𝓖 := 𝓖) (mΩ := mΩ)
    (P := P)     (Y := id) (W := id) (h := fun q => Φ (q.1, I q)) h𝓖 measurable_id hid
    hidind hg (hint.congr hdiag)
  filter_upwards [key] with ω hω
  exact hω.congr (hI.mono fun ω' hω' => by simp only [id, hω' ω])

/-- The set where a jointly measurable field `U` satisfies `Ψ(U ω, x) = U ω x` is measurable. -/
private theorem fieldLaw_measurableSet_eq [StandardBorelSpace E] {m : MeasurableSpace Ω}
    {Ψ : (S → E) × S → E} (hΨ : Measurable Ψ) {U : Ω → S → E}
    (hU : Measurable (Function.uncurry U)) :
    MeasurableSet {p : Ω × S | Ψ (U p.1, p.2) = U p.1 p.2} :=
  measurableSet_eq_fun (hΨ.comp
    (((Measurable.of_eval fun _ => hU.comp measurable_prodMk_right).comp measurable_fst).prodMk
      measurable_snd)) hU

/-- Jointly measurable random fields with the same law (on the product σ-algebra, for instance by
`identDistrib_of_fdd`) have identically distributed functionals `∫ k(x, W(x)) dμ(x)`. -/
theorem identDistrib_integral_field [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P'] {W : Ω → S → E}
    {W' : Ω' → S → E} (hW : Measurable (Function.uncurry W))
    (hW' : Measurable (Function.uncurry W')) (hlaw : IdentDistrib W W' P P') (μ : Measure S)
    [SFinite μ] {k : S × E → F} (hk : Measurable k) :
    IdentDistrib (fun ω => ∫ x, k (x, W ω x) ∂μ) (fun ω => ∫ x, k (x, W' ω x) ∂μ) P P' := by
  have hWm : Measurable W := .of_eval fun x => hW.comp measurable_prodMk_right
  have hW'm : Measurable W' := .of_eval fun x => hW'.comp measurable_prodMk_right
  obtain ⟨V, hVm, hVW⟩ := exists_measurable_prod_ae_eq (P := P)
    (𝓦 := MeasurableSpace.comap W inferInstance) hWm.comap_le μ hW
    fun x => (measurable_pi_apply x).comp (comap_measurable W)
  -- `V(ω, x)` is a measurable function `Ψ(W ω, x)` of the whole path
  have hfac : (MeasurableSpace.comap W inferInstance).prod mS =
      MeasurableSpace.comap (Prod.map W (id : S → S)) inferInstance := by
    simp only [Prod.instMeasurableSpace, MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp]
    rfl
  have hVm' : Measurable[MeasurableSpace.comap (Prod.map W (id : S → S)) inferInstance]
      (Function.uncurry V) := hfac ▸ hVm
  obtain ⟨Ψ, hΨ, hΨV⟩ := Measurable.exists_eq_measurable_comp hVm'
  have hV : ∀ ω x, V ω x = Ψ (W ω, x) := fun ω x => congrFun hΨV (ω, x)
  have hae : ∀ᵐ x ∂μ, ∀ᵐ ω ∂P, Ψ (W ω, x) = W ω x :=
    (Measure.ae_ae_comm (p := fun ω x => Ψ (W ω, x) = W ω x)
      (fieldLaw_measurableSet_eq hΨ hW)).1
      (hVW.mono fun ω hω => hω.mono fun x hx => by rw [← hV]; exact hx)
  have hae' : ∀ᵐ x ∂μ, ∀ᵐ ω ∂P', Ψ (W' ω, x) = W' ω x := by
    filter_upwards [hae] with x hx
    exact hlaw.ae_snd (p := fun w => Ψ (w, x) = w x)
      (measurableSet_eq_fun (hΨ.comp measurable_prodMk_right) (measurable_pi_apply x)) hx
  have hae'' : ∀ᵐ ω ∂P', ∀ᵐ x ∂μ, Ψ (W' ω, x) = W' ω x :=
    (Measure.ae_ae_comm (p := fun ω x => Ψ (W' ω, x) = W' ω x)
      (fieldLaw_measurableSet_eq hΨ hW')).2 hae'
  have hΘ : Measurable fun w : S → E => ∫ x, k (x, Ψ (w, x)) ∂μ :=
    (StronglyMeasurable.integral_prod_right' (f := fun p : (S → E) × S => k (p.2, Ψ p))
      (hk.comp (measurable_snd.prodMk hΨ)).stronglyMeasurable).measurable
  have h1 : (fun ω => ∫ x, k (x, Ψ (W ω, x)) ∂μ) =ᵐ[P] fun ω => ∫ x, k (x, W ω x) ∂μ :=
    hVW.mono fun ω hω => integral_congr_ae (hω.mono fun x hx => by simp only [← hV, hx])
  have h2 : (fun ω => ∫ x, k (x, Ψ (W' ω, x)) ∂μ) =ᵐ[P'] fun ω => ∫ x, k (x, W' ω x) ∂μ :=
    hae''.mono fun ω hω => integral_congr_ae (hω.mono fun x hx => by simp only [hx])
  have h3 := hlaw.comp hΘ
  refine (IdentDistrib.of_ae_eq (h3.aemeasurable_fst) h1).symm.trans
    (h3.trans (IdentDistrib.of_ae_eq h3.aemeasurable_snd h2))

end MatrixChaos
