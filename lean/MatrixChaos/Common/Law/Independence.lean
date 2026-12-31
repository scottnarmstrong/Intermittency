module

public import MatrixChaos.Common.Law.Convergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Independence passes to limits in probability

No measurability of the approximating variables is assumed. The proof compares the events
`{Xlim ∈ F}`, for closed `F`, with `{X n ∈ thickening of F}`.

For random matrices converging in `L²` use `TendstoInL2.indepFun` and `TendstoInL2.indep_comap`.
Independence from a whole family, rather than finitely many of its members, is
`ProbabilityTheory.IndepFun.indepFun_process`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal

namespace MatrixChaos

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {l : Filter ι}
  {E F : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoEMetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- The law of the neighbourhoods of a closed set converges to the law of the set. -/
private theorem tendsto_measure_preimage_cthickening [IsFiniteMeasure P] {Z : Ω → E}
    (hZ : Measurable Z) {u : Set E} (hu : IsClosed u) :
    Tendsto (fun ε : ℝ => P (Z ⁻¹' cthickening (ε + ε) u)) (𝓝[>] 0) (𝓝 (P (Z ⁻¹' u))) := by
  have h2 : Tendsto (fun ε : ℝ => ε + ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε + ε) (𝓝 0) (𝓝 (0 + 0)) := tendsto_id.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := (tendsto_measure_cthickening_of_isClosed (μ := P.map Z)
    ⟨1, one_pos, measure_ne_top _ _⟩ hu).comp h2
  rw [Measure.map_apply hZ hu.measurableSet] at this
  exact this.congr fun ε => Measure.map_apply hZ isClosed_cthickening.measurableSet

/-- The inequality `≤` of independence on a product of closed sets, for the limits. -/
private theorem measure_inter_preimage_le_of_tendstoInMeasure [IsProbabilityMeasure P] [l.NeBot]
    {X : ι → Ω → E} {Y : ι → Ω → F} {Xlim : Ω → E} {Ylim : Ω → F}
    (h : ∀ n, IndepFun (X n) (Y n) P) (hX : TendstoInMeasure P X l Xlim)
    (hY : TendstoInMeasure P Y l Ylim) (hXm : Measurable Xlim) (hYm : Measurable Ylim)
    {s : Set E} {t : Set F} (hs : IsClosed s) (ht : IsClosed t) :
    P (Xlim ⁻¹' s ∩ Ylim ⁻¹' t) ≤ P (Xlim ⁻¹' s) * P (Ylim ⁻¹' t) := by
  -- the bound with `s`, `t` replaced on the right by their closed `2ε`-neighbourhoods
  have key : ∀ ε : ℝ, 0 < ε → P (Xlim ⁻¹' s ∩ Ylim ⁻¹' t) ≤
      P (Xlim ⁻¹' cthickening (ε + ε) s) * P (Ylim ⁻¹' cthickening (ε + ε) t) := by
    intro ε hε
    set η := ENNReal.ofReal ε with hη
    have hη0 : 0 < η := ENNReal.ofReal_pos.2 hε
    have h2η : ENNReal.ofReal (ε + ε) = η + η := ENNReal.ofReal_add hε.le hε.le
    set D := fun n => {ω | η ≤ edist (X n ω) (Xlim ω)}
    set D' := fun n => {ω | η ≤ edist (Y n ω) (Ylim ω)}
    have bound : ∀ n, P (Xlim ⁻¹' s ∩ Ylim ⁻¹' t) ≤
        (P (Xlim ⁻¹' cthickening (ε + ε) s) + P (D n)) *
          (P (Ylim ⁻¹' cthickening (ε + ε) t) + P (D' n)) + (P (D n) + P (D' n)) := by
      intro n
      have hsub : Xlim ⁻¹' s ∩ Ylim ⁻¹' t ⊆
          (X n ⁻¹' cthickening ε s ∩ Y n ⁻¹' cthickening ε t) ∪ (D n ∪ D' n) := by
        rintro ω ⟨hωs, hωt⟩
        by_cases h1 : ω ∈ D n
        · exact .inr (.inl h1)
        by_cases h2 : ω ∈ D' n
        · exact .inr (.inr h2)
        refine .inl ⟨?_, ?_⟩
        · exact (infEDist_le_edist_of_mem (show Xlim ω ∈ s from hωs)).trans (not_le.1 h1).le
        · exact (infEDist_le_edist_of_mem (show Ylim ω ∈ t from hωt)).trans (not_le.1 h2).le
      have hXn : X n ⁻¹' cthickening ε s ⊆ Xlim ⁻¹' cthickening (ε + ε) s ∪ D n := by
        intro ω hω
        by_cases h1 : ω ∈ D n
        · exact .inr h1
        refine .inl (show infEDist (Xlim ω) s ≤ ENNReal.ofReal (ε + ε) from ?_)
        rw [h2η]
        refine infEDist_le_edist_add_infEDist.trans (add_le_add ?_ hω)
        rw [edist_comm]
        exact (not_le.1 h1).le
      have hYn : Y n ⁻¹' cthickening ε t ⊆ Ylim ⁻¹' cthickening (ε + ε) t ∪ D' n := by
        intro ω hω
        by_cases h2 : ω ∈ D' n
        · exact .inr h2
        refine .inl (show infEDist (Ylim ω) t ≤ ENNReal.ofReal (ε + ε) from ?_)
        rw [h2η]
        refine infEDist_le_edist_add_infEDist.trans (add_le_add ?_ hω)
        rw [edist_comm]
        exact (not_le.1 h2).le
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add ?_ (measure_union_le _ _)))
      rw [(h n).measure_inter_preimage_eq_mul _ _ isClosed_cthickening.measurableSet
        isClosed_cthickening.measurableSet]
      exact mul_le_mul' ((measure_mono hXn).trans (measure_union_le _ _))
        ((measure_mono hYn).trans (measure_union_le _ _))
    have hD : Tendsto (fun n => P (D n)) l (𝓝 0) := hX η hη0
    have hD' : Tendsto (fun n => P (D' n)) l (𝓝 0) := hY η hη0
    have hlim := (ENNReal.Tendsto.mul (hD.const_add (P (Xlim ⁻¹' cthickening (ε + ε) s)))
      (.inr (by finiteness)) (hD'.const_add (P (Ylim ⁻¹' cthickening (ε + ε) t)))
      (.inr (by finiteness))).add (hD.add hD')
    simp only [add_zero] at hlim
    exact ge_of_tendsto' hlim bound
  refine ge_of_tendsto (ENNReal.Tendsto.mul (tendsto_measure_preimage_cthickening hXm hs) (.inr (by finiteness))
    (tendsto_measure_preimage_cthickening hYm ht) (.inr (by finiteness))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

/-- Independence of two random elements passes to limits in probability. -/
theorem IndepFun.of_tendstoInMeasure [IsProbabilityMeasure P] [l.NeBot]
    {X : ι → Ω → E} {Y : ι → Ω → F} {Xlim : Ω → E} {Ylim : Ω → F}
    (h : ∀ n, IndepFun (X n) (Y n) P) (hX : TendstoInMeasure P X l Xlim)
    (hY : TendstoInMeasure P Y l Ylim) (hXm : AEMeasurable Xlim P) (hYm : AEMeasurable Ylim P) :
    IndepFun Xlim Ylim P := by
  -- reduce to measurable limits
  wlog hm : Measurable Xlim ∧ Measurable Ylim generalizing Xlim Ylim
  · exact (this (hX.congr_right hXm.ae_eq_mk) (hY.congr_right hYm.ae_eq_mk)
      hXm.measurable_mk.aemeasurable hYm.measurable_mk.aemeasurable
      ⟨hXm.measurable_mk, hYm.measurable_mk⟩).congr hXm.ae_eq_mk.symm hYm.ae_eq_mk.symm
  obtain ⟨hXm', hYm'⟩ := hm
  have le_closed : ∀ s : Set E, IsClosed s → ∀ t : Set F, IsClosed t →
      P (Xlim ⁻¹' s ∩ Ylim ⁻¹' t) ≤ P (Xlim ⁻¹' s) * P (Ylim ⁻¹' t) := fun s hs t ht =>
    measure_inter_preimage_le_of_tendstoInMeasure h hX hY hXm' hYm' hs ht
  have le_open : ∀ s : Set E, IsClosed s → ∀ u : Set F, IsOpen u →
      P (Xlim ⁻¹' s ∩ Ylim ⁻¹' u) ≤ P (Xlim ⁻¹' s) * P (Ylim ⁻¹' u) := by
    intro s hs u hu
    obtain ⟨c, hc, -, hcu, hmono⟩ := hu.exists_iUnion_isClosed
    have hmono' : Monotone fun k => Xlim ⁻¹' s ∩ Ylim ⁻¹' c k := fun a b hab =>
      Set.inter_subset_inter_right _ (Set.preimage_mono (hmono hab))
    rw [← hcu, Set.preimage_iUnion, Set.inter_iUnion, hmono'.measure_iUnion]
    exact iSup_le fun k => (le_closed s hs (c k) (hc k)).trans
      (mul_le_mul_right (measure_mono (Set.subset_iUnion (fun k => Ylim ⁻¹' c k) k)) _)
  refine IndepSets.indep (p1 := {a | ∃ s ∈ {s : Set E | IsClosed s}, Xlim ⁻¹' s = a})
    (p2 := {b | ∃ t ∈ {t : Set F | IsClosed t}, Ylim ⁻¹' t = b}) hXm'.comap_le hYm'.comap_le
    (isPiSystem_isClosed.comap Xlim) (isPiSystem_isClosed.comap Ylim) ?_ ?_ ?_
  · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed,
      MeasurableSpace.comap_generateFrom]
    rfl
  · rw [BorelSpace.measurable_eq (α := F), borel_eq_generateFrom_isClosed,
      MeasurableSpace.comap_generateFrom]
    rfl
  rw [IndepSets_iff]
  rintro - - ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have hs : IsClosed s := hs
  have ht : IsClosed t := ht
  refine le_antisymm (le_closed s hs t ht) ?_
  have htm : MeasurableSet (Ylim ⁻¹' t) := hYm' ht.measurableSet
  have hsum : P (Xlim ⁻¹' s ∩ Ylim ⁻¹' t) + P (Xlim ⁻¹' s ∩ Ylim ⁻¹' tᶜ) = P (Xlim ⁻¹' s) := by
    rw [Set.preimage_compl, ← Set.sdiff_eq]
    exact measure_inter_add_sdiff _ htm
  have htot : P (Ylim ⁻¹' t) + P (Ylim ⁻¹' tᶜ) = 1 := by
    rw [Set.preimage_compl, measure_add_measure_compl htm, measure_univ]
  refine ENNReal.le_of_add_le_add_right
    (a := P (Xlim ⁻¹' s) * P (Ylim ⁻¹' tᶜ)) (by finiteness) ?_
  rw [← mul_add, htot, mul_one]
  exact hsum.symm.le.trans (add_le_add_right (le_open s hs tᶜ ht.isOpen_compl) _)

/-- Independence of a random element from a σ-algebra passes to limits in probability. -/
theorem Indep.comap_of_tendstoInMeasure {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [l.NeBot] (h𝒢 : 𝒢 ≤ mΩ) {X : ι → Ω → E}
    {Xlim : Ω → E} (h : ∀ n, Indep (MeasurableSpace.comap (X n) inferInstance) 𝒢 P)
    (hX : TendstoInMeasure P X l Xlim) (hm : Measurable Xlim) :
    Indep (MeasurableSpace.comap Xlim inferInstance) 𝒢 P := by
  rw [Indep_iff]
  intro a b ha hb
  -- apply the two-variable form to the indicator of `b`
  set Y : Ω → ℝ := b.indicator fun _ => 1 with hYdef
  have hY𝒢 : Measurable[𝒢] Y := Measurable.indicator measurable_const hb
  have hYm : Measurable Y := hY𝒢.mono h𝒢 le_rfl
  have hconst : TendstoInMeasure P (fun _ : ι => Y) l Y := by
    intro ε hε
    simp [hε.not_ge]
  have hind : IndepFun Xlim Y P :=
    IndepFun.of_tendstoInMeasure (fun n => indep_of_indep_of_le_right (h n) hY𝒢.comap_le)
      hX hconst hm.aemeasurable hYm.aemeasurable
  have hb' : Y ⁻¹' {1} = b := by
    ext ω
    by_cases hω : ω ∈ b <;> simp [hYdef, hω]
  obtain ⟨s, hs, rfl⟩ := ha
  rw [← hb']
  exact hind.measure_inter_preimage_eq_mul _ _ hs (measurableSet_singleton 1)

section Matrix

variable {d : ℕ} {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [l.NeBot] {A B : ι → Ω → Matrix (Fin d) (Fin d) ℝ}
  {L M : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Independence of two random matrices passes to their `L²` limits. -/
theorem TendstoInL2.indepFun (hA : TendstoInL2 P A l L) (hB : TendstoInL2 P B l M)
    (h : ∀ n, IndepFun (A n) (B n) P) : IndepFun L M P :=
  IndepFun.of_tendstoInMeasure (E := Fin d → Fin d → ℝ) (F := Fin d → Fin d → ℝ)
    (X := fun n ω => Matrix.of.symm (A n ω)) (Y := fun n ω => Matrix.of.symm (B n ω))
    (Xlim := fun ω => Matrix.of.symm (L ω)) (Ylim := fun ω => Matrix.of.symm (M ω)) h
    hA.tendstoInMeasure hB.tendstoInMeasure hA.aemeasurable hB.aemeasurable

/-- Independence of a random matrix from a σ-algebra passes to its `L²` limit. -/
theorem TendstoInL2.indep_comap (hA : TendstoInL2 P A l L) (h𝒢 : 𝒢 ≤ mΩ)
    (h : ∀ n, Indep (MeasurableSpace.comap (A n) inferInstance) 𝒢 P) (hm : Measurable L) :
    Indep (MeasurableSpace.comap L inferInstance) 𝒢 P :=
  Indep.comap_of_tendstoInMeasure (E := Fin d → Fin d → ℝ)
    (X := fun n ω => Matrix.of.symm (A n ω)) (Xlim := fun ω => Matrix.of.symm (L ω)) h𝒢 h
    hA.tendstoInMeasure hm

end Matrix

end MatrixChaos
