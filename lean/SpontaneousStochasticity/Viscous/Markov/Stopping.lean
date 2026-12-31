module

public import SpontaneousStochasticity.Viscous.Markov.Descent
public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import MarkovProcess.Path.Stopping

/-!
# Lifting raw stopping events from Euclidean paths

A finite stopping decision is accepted as long as the path prefix through that
decision lies in the live part. This gives a lift in the raw canonical
filtration, including on compactified paths that later reach infinity.
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set ContinuousPath
open scoped ENNReal NNReal

private theorem stoppedPath_measurable_at {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [RegularSpace X] [MeasurableSpace X] [BorelSpace X]
    (t : NNReal) :
    Measurable[canonicalFiltration (alpha := X) t, borel (ContinuousPath X)]
      (stoppedPath t) := by
  rw [measurable_iff_comap_le]
  conv_lhs => rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ ?_
  conv_lhs => rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := X)]
  exact ((measurable_coordinateProcess_canonicalFiltration (alpha := X) (min s t)).mono
    (canonicalFiltration.mono (min_le_right s t)) le_rfl).comap_le

private theorem mem_iff_of_agree {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {t : NNReal}
    {u v : ContinuousPath X} (huv : ∀ s ≤ t, u s = v s)
    {A : Set (ContinuousPath X)} (hA : MeasurableSet[canonicalFiltration (alpha := X) t] A) :
    u ∈ A ↔ v ∈ A := by
  have hle : canonicalFiltration (alpha := X) t ≤
      MeasurableSpace.comap (stoppedPath t) (borel (ContinuousPath X)) := by
    change (⨆ s : Iic t, MeasurableSpace.comap (coordinateProcess (alpha := X) s)
        inferInstance) ≤ _
    refine iSup_le fun s ↦ ?_
    have heq : coordinateProcess (alpha := X) s =
        coordinateProcess s ∘ stoppedPath t := by
      funext w
      exact (stoppedPath_apply_of_le t w s s.property).symm
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_coordinateProcess s).comap_le
  obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.1 (hle _ hA)
  have heq : stoppedPath t u = stoppedPath t v :=
    ContinuousPath.ext fun s ↦ huv (min s t) (min_le_right s t)
  change stoppedPath t u ∈ B ↔ stoppedPath t v ∈ B
  rw [heq]

variable {d : ℕ}

private abbrev livePrefix (t : NNReal) : Set (ContinuousPath (OnePoint (Vec d))) :=
  {w | ∀ s ≤ t, w s ∈ range ((↑) : Vec d → OnePoint (Vec d))}

private theorem measurableSet_livePrefix (t : NNReal) :
    MeasurableSet[canonicalFiltration (alpha := OnePoint (Vec d)) t] (livePrefix (d := d) t) := by
  have heq : livePrefix (d := d) t = stoppedPath t ⁻¹' range livePath := by
    ext w
    change (∀ s ≤ t, w s ∈ range ((↑) : Vec d → OnePoint (Vec d))) ↔
      stoppedPath t w ∈ range livePath
    rw [mem_range_livePath]
    constructor
    · intro hw s
      exact hw (min s t) (min_le_right _ _)
    · intro hw s hs
      simpa only [stoppedPath_apply_of_le t w s hs] using hw s
  rw [heq]
  exact stoppedPath_measurable_at t livePath_measurableEmbedding.measurableSet_range

private noncomputable abbrev readPrefix (t : NNReal) (w : ContinuousPath (OnePoint (Vec d))) :=
  descendLivePath (stoppedPath t w)

private theorem readPrefix_coe {s t : NNReal} {w : ContinuousPath (OnePoint (Vec d))}
    (hw : w ∈ livePrefix t) (hst : s ≤ t) :
    (readPrefix t w s : OnePoint (Vec d)) = w s := by
  have hall (u : NNReal) : stoppedPath t w u ∈ range ((↑) : Vec d → OnePoint (Vec d)) := by
    rw [stoppedPath_apply]
    exact hw _ (min_le_right u t)
  have h := (descendLivePath_spec (d := d)).2.2 (stoppedPath t w) hall
  have hs := congrArg (fun v : ContinuousPath (OnePoint (Vec d)) ↦ v s) h
  simpa only [livePath_apply, stoppedPath_apply_of_le t w s hst] using hs

private theorem readPrefix_agree {s t r : NNReal} {w : ContinuousPath (OnePoint (Vec d))}
    (hs : w ∈ livePrefix s) (ht : w ∈ livePrefix t) (hrs : r ≤ s) (hrt : r ≤ t) :
    readPrefix s w r = readPrefix t w r :=
  OnePoint.coe_injective ((readPrefix_coe hs hrs).trans (readPrefix_coe ht hrt).symm)

private theorem stopping_eq_of_agree {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {t : NNReal}
    {u v : ContinuousPath (Vec d)} (huv : ∀ s ≤ t, u s = v s)
    (hu : tau u ≤ (t : WithTop NNReal)) :
    tau u = tau v := by
  have bound {a b : ContinuousPath (Vec d)} (hab : ∀ s ≤ t, a s = b s)
      (ha : tau a ≤ (t : WithTop NNReal)) : tau b ≤ tau a := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ha.trans_lt (WithTop.coe_lt_top t)).ne
    rw [← hr] at ha ⊢
    exact (mem_iff_of_agree (fun s hs ↦ hab s (hs.trans (WithTop.coe_le_coe.mp ha)))
      (htau r)).mp (hr.symm.le)
  have hv := bound huv hu
  exact le_antisymm (bound (fun s hs ↦ (huv s hs).symm) (hv.trans hu)) hv

private def accepts (tau : ContinuousPath (Vec d) → WithTop NNReal)
    (w : ContinuousPath (OnePoint (Vec d))) (r : NNReal) : Prop :=
  w ∈ livePrefix r ∧ tau (readPrefix r w) = (r : WithTop NNReal)

private theorem accepts_unique {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {w : ContinuousPath (OnePoint (Vec d))}
    {r s : NNReal} (hr : accepts tau w r) (hs : accepts tau w s) : r = s := by
  wlog hrs : r ≤ s generalizing r s
  · exact (this hs hr (le_of_not_ge hrs)).symm
  have he := stopping_eq_of_agree htau
    (fun q hq ↦ readPrefix_agree hr.1 hs.1 hq (hq.trans hrs)) hr.2.le
  exact WithTop.coe_injective (hr.2.symm.trans (he.trans hs.2))

private noncomputable def liftedTime (tau : ContinuousPath (Vec d) → WithTop NNReal)
    (w : ContinuousPath (OnePoint (Vec d))) : WithTop NNReal :=
  open Classical in
  if h : ∃! r, accepts tau w r then (h.exists.choose : WithTop NNReal) else ⊤

private theorem liftedTime_eq_of_accepts {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {w : ContinuousPath (OnePoint (Vec d))}
    {r : NNReal} (hr : accepts tau w r) : liftedTime tau w = r := by
  have he : ∃! s, accepts tau w s := ⟨r, hr, fun _ hs ↦ accepts_unique htau hs hr⟩
  rw [liftedTime, dite_eq_left he, accepts_unique htau he.exists.choose_spec hr]

private theorem liftedTime_le_iff {tau : ContinuousPath (Vec d) → WithTop NNReal}
    {w : ContinuousPath (OnePoint (Vec d))} {t : NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) :
    liftedTime tau w ≤ (t : WithTop NNReal) ↔ ∃ r ≤ t, accepts tau w r := by
  classical
  constructor
  · intro h
    by_cases he : ∃! r, accepts tau w r
    · rw [liftedTime, dite_eq_left he, WithTop.coe_le_coe] at h
      exact ⟨_, h, he.exists.choose_spec⟩
    · rw [liftedTime, dite_eq_right he] at h
      exact (WithTop.not_top_le_coe t h).elim
  · rintro ⟨r, hrt, hr⟩
    rw [liftedTime_eq_of_accepts htau hr, WithTop.coe_le_coe]
    exact hrt

private def liftedEvent (tau : ContinuousPath (Vec d) → WithTop NNReal)
    (A : Set (ContinuousPath (Vec d))) : Set (ContinuousPath (OnePoint (Vec d))) :=
  {w | ∃ r, accepts tau w r ∧ readPrefix r w ∈ A}

private def observedEvent (tau : ContinuousPath (Vec d) → WithTop NNReal)
    (A : Set (ContinuousPath (Vec d))) (t : NNReal) : Set (ContinuousPath (OnePoint (Vec d))) :=
  livePrefix t ∩ readPrefix t ⁻¹' (A ∩ {v | tau v ≤ (t : WithTop NNReal)})

private theorem observedEvent_measurable {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {A : Set (ContinuousPath (Vec d))}
    (hA : MeasurableSet[htau.measurableSpace] A) (t : NNReal) :
    MeasurableSet[canonicalFiltration (alpha := OnePoint (Vec d)) t] (observedEvent tau A t) :=
  (measurableSet_livePrefix t).inter
    (((descendLivePath_spec (d := d)).1.comp (stoppedPath_measurable_at t))
      ((canonicalFiltration (alpha := Vec d)).le t _ (hA.2 t)))

private theorem accepts_mem_iff_observed {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {A : Set (ContinuousPath (Vec d))}
    (hA : MeasurableSet[htau.measurableSpace] A)
    {w : ContinuousPath (OnePoint (Vec d))} (t : NNReal) :
    w ∈ observedEvent tau A t ↔
      w ∈ livePrefix t ∧ ∃ r ≤ t, accepts tau w r ∧ readPrefix r w ∈ A := by
  constructor
  · rintro ⟨hl, hm, hτ⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hτ.trans_lt (WithTop.coe_lt_top t)).ne
    have hrs : r ≤ t := WithTop.coe_le_coe.mp (hr.le.trans hτ)
    have hrl : w ∈ livePrefix r := fun q hq ↦ hl q (hq.trans hrs)
    have ha := fun (q : NNReal) (hq : q ≤ r) ↦ readPrefix_agree hl hrl (hq.trans hrs) hq
    have he := stopping_eq_of_agree htau ha hr.ge
    have hmem := (mem_iff_of_agree ha (hA.2 r)).mp ⟨hm, hr.ge⟩
    exact ⟨hl, r, hrs, ⟨hrl, he.symm.trans hr.symm⟩, hmem.1⟩
  · rintro ⟨hl, r, hrt, hr, hmem⟩
    have ha := fun (q : NNReal) (hq : q ≤ r) ↦ readPrefix_agree hr.1 hl hq (hq.trans hrt)
    have hm := (mem_iff_of_agree ha (hA.2 r)).mp ⟨hmem, hr.2.le⟩
    exact ⟨hl, hm.1, hm.2.trans (WithTop.coe_le_coe.mpr hrt)⟩

private theorem liftedEvent_inter_le {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {A : Set (ContinuousPath (Vec d))}
    (hA : MeasurableSet[htau.measurableSpace] A) (t : NNReal) :
    liftedEvent tau A ∩ {w | liftedTime tau w ≤ (t : WithTop NNReal)} =
      observedEvent tau A t ∪ ⋃ q : DenseTime,
        ⋃ (_ : DenseTime.castOrderEmbedding q ≤ t),
          observedEvent tau A (DenseTime.castOrderEmbedding q) := by
  ext w
  have hw (s : NNReal) := accepts_mem_iff_observed htau hA (w := w) s
  constructor
  · rintro ⟨⟨r, hr, hmem⟩, hrt⟩
    have hrt' : r ≤ t := WithTop.coe_le_coe.mp ((liftedTime_eq_of_accepts htau hr).symm.le.trans hrt)
    by_cases hl : w ∈ livePrefix t
    · exact Or.inl ((hw t).2 ⟨hl, r, hrt', hr, hmem⟩)
    · have hrtlt : r < t := lt_of_le_of_ne hrt' (fun h ↦ hl (h ▸ hr.1))
      have hopen : IsOpen ((w : NNReal → OnePoint (Vec d)) ⁻¹'
          range ((↑) : Vec d → OnePoint (Vec d))) :=
        OnePoint.isOpen_range_coe.preimage w.continuous
      obtain ⟨u, hru, hu⟩ := exists_Ico_subset_of_mem_nhds
        (hopen.mem_nhds (hr.1 r le_rfl)) (exists_gt r)
      obtain ⟨_, ⟨q, rfl⟩, hrq, hqu⟩ :=
        ContinuousPath.denseRange_castOrderEmbedding.exists_between (lt_min hrtlt hru)
      have hpt := hqu.le.trans (min_le_left t u)
      have hpLive : w ∈ livePrefix (DenseTime.castOrderEmbedding q) := by
        intro s hs
        by_cases hsr : s ≤ r
        · exact hr.1 s hsr
        · exact hu ⟨le_of_not_ge hsr, hs.trans_lt (hqu.trans_le (min_le_right t u))⟩
      exact Or.inr (mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hpt,
        (hw _).2 ⟨hpLive, r, hrq.le, hr, hmem⟩⟩⟩)
  · have include_event (s : NNReal) (hst : s ≤ t) (hs : w ∈ observedEvent tau A s) :
        w ∈ liftedEvent tau A ∩ {w | liftedTime tau w ≤ (t : WithTop NNReal)} := by
      obtain ⟨_, r, hrs, hr, hmem⟩ := (hw s).mp hs
      exact ⟨⟨r, hr, hmem⟩, (liftedTime_le_iff htau).2 ⟨r, hrs.trans hst, hr⟩⟩
    rintro (ht | hq)
    · exact include_event t le_rfl ht
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hq
      obtain ⟨hqt, hq⟩ := mem_iUnion.mp hq
      exact include_event _ hqt hq

private theorem liftedEvent_inter_le_measurable {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {A : Set (ContinuousPath (Vec d))}
    (hA : MeasurableSet[htau.measurableSpace] A) (t : NNReal) :
    MeasurableSet[canonicalFiltration (alpha := OnePoint (Vec d)) t]
      (liftedEvent tau A ∩ {w | liftedTime tau w ≤ (t : WithTop NNReal)}) := by
  rw [liftedEvent_inter_le htau hA]
  exact (observedEvent_measurable htau hA t).union
    (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hqt ↦
      canonicalFiltration.mono hqt _ (observedEvent_measurable htau hA _))

private theorem liftedTime_isStoppingTime {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) :
    IsStoppingTime canonicalFiltration (liftedTime tau) := by
  intro t
  convert liftedEvent_inter_le_measurable htau (A := univ) MeasurableSet.univ t using 1
  ext w
  exact ⟨fun hw ↦ by
    obtain ⟨r, _, hr⟩ := (liftedTime_le_iff htau).mp hw
    exact ⟨⟨r, hr, trivial⟩, hw⟩, fun hw ↦ hw.2⟩

private theorem liftedEvent_measurable {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {A : Set (ContinuousPath (Vec d))}
    (hA : MeasurableSet[htau.measurableSpace] A) :
    MeasurableSet[(liftedTime_isStoppingTime htau).measurableSpace] (liftedEvent tau A) := by
  refine ⟨?_, liftedEvent_inter_le_measurable htau hA⟩
  have hu : liftedEvent tau A = ⋃ n : ℕ,
      liftedEvent tau A ∩ {w | liftedTime tau w ≤ ((n : NNReal) : WithTop NNReal)} := by
    ext w
    constructor
    · rintro ⟨r, hr, hm⟩
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact mem_iUnion.2 ⟨n, ⟨r, hr, hm⟩, (liftedTime_le_iff htau).2 ⟨r, hn, hr⟩⟩
    · intro hw
      obtain ⟨_, hw⟩ := mem_iUnion.mp hw
      exact hw.1
  rw [hu]
  exact MeasurableSet.iUnion fun n ↦ le_iSup (fun t ↦ canonicalFiltration t) (n : NNReal)
    _ (liftedEvent_inter_le_measurable htau hA n)

/-- A Euclidean raw stopping time and its stopped event have raw compactified
lifts that agree along the live embedding on the finite part. -/
theorem exists_livePath_stoppingTime_lift
    {tau : ContinuousPath (Vec d) → WithTop NNReal}
    (htau : IsStoppingTime canonicalFiltration tau) {A : Set (ContinuousPath (Vec d))}
    (hA : MeasurableSet[htau.measurableSpace] A) :
    ∃ (sigma : ContinuousPath (OnePoint (Vec d)) → WithTop NNReal)
      (hsigma : IsStoppingTime canonicalFiltration sigma)
      (B : Set (ContinuousPath (OnePoint (Vec d)))),
      MeasurableSet[hsigma.measurableSpace] B ∧
      (∀ w, sigma (livePath w) = tau w) ∧
      livePath ⁻¹' (B ∩ {w | sigma w < ⊤}) = A ∩ {w | tau w < ⊤} := by
  have hl (w : ContinuousPath (Vec d)) (r : NNReal) : livePath w ∈ livePrefix r :=
    fun s _ ↦ (mem_range_livePath _).1 (mem_range_self w) s
  have ha (w : ContinuousPath (Vec d)) (r : NNReal) :
      ∀ s ≤ r, readPrefix r (livePath w) s = w s :=
    fun s hs ↦ OnePoint.coe_injective ((readPrefix_coe (hl w r) hs).trans (livePath_apply w s))
  have he (w : ContinuousPath (Vec d)) (r : NNReal) (hr : tau w = r) :
      accepts tau (livePath w) r :=
    ⟨hl w r, (stopping_eq_of_agree htau (fun s hs ↦ (ha w r s hs).symm) hr.le).symm.trans hr⟩
  have htime (w : ContinuousPath (Vec d)) : liftedTime tau (livePath w) = tau w := by
    cases hw : tau w with
    | top =>
      by_contra hn
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hn
      obtain ⟨s, _, hs⟩ := (liftedTime_le_iff htau).mp hr.ge
      exact (WithTop.not_top_le_coe s) (hw ▸
        (mem_iff_of_agree (ha w s) (htau s)).mp hs.2.le)
    | coe r => exact liftedTime_eq_of_accepts htau (he w r hw)
  refine ⟨liftedTime tau, liftedTime_isStoppingTime htau, liftedEvent tau A,
    liftedEvent_measurable htau hA, htime, ?_⟩
  ext w
  change (∃ r, accepts tau (livePath w) r ∧ readPrefix r (livePath w) ∈ A) ∧
      liftedTime tau (livePath w) < ⊤ ↔ w ∈ A ∧ tau w < ⊤
  rw [htime]
  constructor
  · rintro ⟨⟨r, hr, hmem⟩, hfin⟩
    exact ⟨((mem_iff_of_agree (ha w r) (hA.2 r)).mp ⟨hmem, hr.2.le⟩).1, hfin⟩
  · rintro ⟨hmem, hfin⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
    have hm := (mem_iff_of_agree (ha w r) (hA.2 r)).mpr ⟨hmem, hr.ge⟩
    exact ⟨⟨r, he w r hr.symm, hm.1⟩, hfin⟩

end SpontaneousStochasticity.Viscous
