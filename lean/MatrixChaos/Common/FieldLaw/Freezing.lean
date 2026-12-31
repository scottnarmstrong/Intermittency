module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Laws of processes, independence of processes, and the freezing lemma

* `identDistrib_of_fdd`: equal finite-dimensional laws give equal laws of the processes.
* `indep_iSup_comap_of_finset`: a process is independent of a σ-algebra if each of its finite
  restrictions is.
* `condExp_comp_indep_eq` (freezing): if `Y` is `𝓖`-measurable and `W` is independent of `𝓖`, then
  `E[h(Y, W) | 𝓖]` is obtained by averaging over `W` with `Y` frozen. `lintegral_comp_indep_eq` and
  `ae_integrable_comp_indep` are the companions which give integrability.

For random fields integrated in the space variable, see `MatrixChaos.Common.FieldLaw.Field`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos

/-- Two processes with the same finite-dimensional laws are identically distributed, as random
elements of the product space. For countable `ι`, the measurability hypotheses follow from that of
the coordinates by `AEMeasurable.of_eval`; for measurable coordinates and any `ι`, use
`Measurable.of_eval`. -/
theorem identDistrib_of_fdd {ι Ω Ω' : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P] {X : ∀ i, Ω → E i} {Y : ∀ i, Ω' → E i}
    (hX : AEMeasurable (fun ω i => X i ω) P) (hY : AEMeasurable (fun ω i => Y i ω) P')
    (h : ∀ s : Finset ι, IdentDistrib (fun ω (i : s) => X i ω) (fun ω (i : s) => Y i ω) P P') :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P P' where
  aemeasurable_fst := hX
  aemeasurable_snd := hY
  map_eq := by
    have hlim := isProjectiveLimit_map hY
    have hfdd : (fun s : Finset ι => P'.map fun ω => s.restrict fun i => Y i ω) =
        fun s : Finset ι => P.map fun ω => s.restrict fun i => X i ω :=
      funext fun s => (h s).map_eq.symm
    rw [hfdd] at hlim
    exact (isProjectiveLimit_map hX).unique hlim

/-- A process is independent of the σ-algebra `𝓖` if every finite restriction of it is.
(For independence from a random element, `ProbabilityTheory.IndepFun.process_indepFun`.) -/
theorem indep_iSup_comap_of_finset {ι Ω : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {𝓖 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {Y : ∀ i, Ω → E i}
    (hY : ∀ i, Measurable (Y i)) (h𝓖 : 𝓖 ≤ mΩ)
    (h : ∀ s : Finset ι,
      Indep (MeasurableSpace.comap (fun ω (i : s) => Y i ω) inferInstance) 𝓖 P) :
    Indep (⨆ i, MeasurableSpace.comap (Y i) inferInstance) 𝓖 P := by
  set m : Finset ι → MeasurableSpace Ω := fun s =>
    MeasurableSpace.comap (fun ω (i : s) => Y i ω) inferInstance with hm
  have hcoord : ∀ (s : Finset ι) i, i ∈ s → MeasurableSpace.comap (Y i) inferInstance ≤ m s :=
    fun s i hi => Measurable.comap_le <|
      (measurable_pi_apply (⟨i, hi⟩ : s)).comp (comap_measurable fun ω (j : s) => Y j ω)
  have hmono : Monotone m := fun s t hst => Measurable.comap_le <|
    @Measurable.of_eval _ _ _ (m t) _ _ fun i =>
      measurable_iff_comap_le.2 (hcoord t i (hst i.2))
  refine indep_of_indep_of_le_left (indep_iSup_of_directed_le h
    (fun s => (Measurable.of_eval fun i : s => hY i).comap_le) h𝓖 hmono.directed_le) ?_
  exact iSup_le fun i => (hcoord {i} i (Finset.mem_singleton_self i)).trans (le_iSup m {i})

-- `𝓖` is always bound before the ambient σ-algebra `mΩ`, so that instance search picks `mΩ`.
variable {Ω α β γ F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} [NormedAddCommGroup F]

/-- Fubini for independent `Z` and `W`: `g(Z, W)` has the same integral as the average of
`g(Z ω, W ω')`. -/
private theorem fieldLaw_integral_indep [NormedSpace ℝ F] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → γ} {W : Ω → β} (hZ : Measurable Z)
    (hW : Measurable W) (hZW : IndepFun Z W P) {g : γ × β → F} (hg : StronglyMeasurable g)
    (hint : Integrable (fun ω => g (Z ω, W ω)) P) :
    StronglyMeasurable (fun z => ∫ ω', g (z, W ω') ∂P) ∧
      Integrable (fun ω => ∫ ω', g (Z ω, W ω') ∂P) P ∧
      ∫ ω, ∫ ω', g (Z ω, W ω') ∂P ∂P = ∫ ω, g (Z ω, W ω) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hZW
  have hpair : Measurable fun ω => (Z ω, W ω) := hZ.prodMk hW
  have hgi : Integrable g ((P.map Z).prod (P.map W)) := by
    rw [← hmap]
    exact (integrable_map_measure hg.aestronglyMeasurable hpair.aemeasurable).2 hint
  have hsec : (fun z => ∫ w, g (z, w) ∂(P.map W)) = fun z => ∫ ω', g (z, W ω') ∂P :=
    funext fun z => integral_map hW.aemeasurable
      (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hH : StronglyMeasurable fun z => ∫ ω', g (z, W ω') ∂P := by
    rw [← hsec]
    exact hg.integral_prod_right'
  have hHi : Integrable (fun z => ∫ ω', g (z, W ω') ∂P) (P.map Z) := hsec ▸ hgi.integral_prod_left
  refine ⟨hH, (integrable_map_measure hH.aestronglyMeasurable hZ.aemeasurable).1 hHi, ?_⟩
  rw [← integral_map hZ.aemeasurable hH.aestronglyMeasurable, ← hsec, ← integral_prod g hgi,
    ← hmap, integral_map hpair.aemeasurable hg.aestronglyMeasurable]

/-- The freezing lemma for a function of `ω ∈ (Ω, 𝓖)` and of `W`. -/
private theorem fieldLaw_condExp_diag [NormedSpace ℝ F] [CompleteSpace F]
    {𝓖 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΩ)
    {W : Ω → β} (hW : Measurable W) (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓖 P)
    {g : Ω × β → F} (hg : StronglyMeasurable[𝓖.prod mβ] g)
    (hint : Integrable (fun ω => g (ω, W ω)) P) :
    P[fun ω => g (ω, W ω) | 𝓖] =ᵐ[P] fun ω => ∫ ω', g (ω, W ω') ∂P := by
  have hid : @Measurable Ω Ω mΩ 𝓖 id := measurable_id'' h𝓖
  have hidW : @IndepFun Ω Ω β mΩ 𝓖 mβ id W P := by
    have h1 : Indep (MeasurableSpace.comap id 𝓖) (MeasurableSpace.comap W mβ) P := by
      have h2 : MeasurableSpace.comap id 𝓖 = 𝓖 := MeasurableSpace.comap_id
      rw [h2]
      exact hind.symm
    exact h1
  have key : ∀ g' : Ω × β → F, StronglyMeasurable[𝓖.prod mβ] g' →
      Integrable (fun ω => g' (ω, W ω)) P →
      StronglyMeasurable[𝓖] (fun ω => ∫ ω', g' (ω, W ω') ∂P) ∧
        Integrable (fun ω => ∫ ω', g' (ω, W ω') ∂P) P ∧
        ∫ ω, ∫ ω', g' (ω, W ω') ∂P ∂P = ∫ ω, g' (ω, W ω) ∂P := fun g' hg' hint' =>
    @fieldLaw_integral_indep Ω β Ω F mβ 𝓖 _ _ mΩ P _ id W hid hW hidW g' hg' hint'
  obtain ⟨hH, hHi, -⟩ := key g hg hint
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓖 hint (fun s _ _ => hHi.integrableOn)
    (fun s hs _ => ?_) hH.aestronglyMeasurable).symm
  set g' : Ω × β → F := (Prod.fst ⁻¹' s).indicator g with hg'
  have hg's : StronglyMeasurable[𝓖.prod mβ] g' :=
    hg.indicator (@measurable_fst Ω β 𝓖 mβ s hs)
  have hdiag : (fun ω => g' (ω, W ω)) = s.indicator fun ω => g (ω, W ω) := rfl
  have hint' : Integrable (fun ω => g' (ω, W ω)) P := by
    rw [hdiag]
    exact hint.indicator (h𝓖 _ hs)
  have h1 : (fun ω => ∫ ω', g' (ω, W ω') ∂P) = s.indicator fun ω => ∫ ω', g (ω, W ω') ∂P := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [hg', Set.indicator, hω]
  have h2 := (key g' hg's hint').2.2
  rw [h1, hdiag, integral_indicator (h𝓖 _ hs), integral_indicator (h𝓖 _ hs)] at h2
  exact h2

/-- **Freezing lemma.** If `Y` is `𝓖`-measurable and `W` is independent of `𝓖`, then
`E[h(Y, W) | 𝓖] = H(Y)` a.s., where `H(y) := E h(y, W)`. -/
theorem condExp_comp_indep_eq [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {𝓖 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΩ) {Y : Ω → α} {W : Ω → β} {h : α × β → F}
    (hY : Measurable[𝓖] Y) (hW : Measurable W)
    (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓖 P) (hh : Measurable h)
    (hint : Integrable (fun ω => h (Y ω, W ω)) P) :
    P[fun ω => h (Y ω, W ω) | 𝓖] =ᵐ[P] fun ω => ∫ ω', h (Y ω, W ω') ∂P :=
  fieldLaw_condExp_diag (g := fun p => h (Y p.1, p.2)) h𝓖 hW hind
    (hh.comp ((hY.comp (@measurable_fst Ω β 𝓖 mβ)).prodMk
      (@measurable_snd Ω β 𝓖 mβ))).stronglyMeasurable hint

/-- Tonelli form of the freezing lemma, for nonnegative functions. No integrability is needed. -/
theorem lintegral_comp_indep_eq {𝓖 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΩ) {Y : Ω → α} {W : Ω → β}
    {h : α × β → ℝ≥0∞} (hY : Measurable[𝓖] Y) (hW : Measurable W)
    (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓖 P) (hh : Measurable h) :
    ∫⁻ ω, h (Y ω, W ω) ∂P = ∫⁻ ω, ∫⁻ ω', h (Y ω, W ω') ∂P ∂P := by
  have hY' : Measurable Y := hY.mono h𝓖 le_rfl
  have hf : IndepFun Y W P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind.symm hY.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hY'.aemeasurable hW.aemeasurable).1 hf
  rw [← lintegral_map hh (hY'.prodMk hW), hmap, lintegral_prod _ hh.aemeasurable,
    lintegral_map hh.lintegral_prod_right' hY']
  exact lintegral_congr fun ω => lintegral_map (hh.comp measurable_prodMk_left) hW

/-- If `h(Y, W)` is integrable in the setting of the freezing lemma, then for a.e. `ω` the frozen
function `h(Y ω, W)` is integrable. (Integrability of `ω ↦ E h(Y ω, W)` follows from
`condExp_comp_indep_eq` and `integrable_condExp`.) -/
theorem ae_integrable_comp_indep [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {𝓖 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΩ) {Y : Ω → α} {W : Ω → β} {h : α × β → F}
    (hY : Measurable[𝓖] Y) (hW : Measurable W)
    (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓖 P) (hh : Measurable h)
    (hint : Integrable (fun ω => h (Y ω, W ω)) P) :
    ∀ᵐ ω ∂P, Integrable (fun ω' => h (Y ω, W ω')) P := by
  have hY' : Measurable Y := hY.mono h𝓖 le_rfl
  have hne := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm,
    lintegral_comp_indep_eq (h := fun p => ‖h p‖ₑ) h𝓖 hY hW hind hh.enorm] at hne
  have hm : Measurable fun ω => ∫⁻ ω', ‖h (Y ω, W ω')‖ₑ ∂P :=
    Measurable.lintegral_prod_right' (f := fun p : Ω × Ω => ‖h (Y p.1, W p.2)‖ₑ)
      (hh.comp ((hY'.comp measurable_fst).prodMk (hW.comp measurable_snd))).enorm
  filter_upwards [ae_lt_top hm hne.ne] with ω hω
  exact ⟨(hh.comp (measurable_const.prodMk hW)).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.2 hω⟩

end MatrixChaos
