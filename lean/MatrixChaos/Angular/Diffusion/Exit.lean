module

public import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Separation.CompletelyRegular

/-! # Hitting times of closed sets by continuous adapted paths

For a continuous adapted process `η` and a closed set `F`, the first entrance time of `F` is a
stopping time of the (not necessarily right-continuous) filtration, attained when finite.
-/

public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace MatrixChaos

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MetricSpace E]

/-- The first time the path `t ↦ η t ω` lies in `F` (`⊤` if it never does). -/
@[expose] noncomputable def hitTime (η : ℝ≥0 → Ω → E) (F : Set E) (ω : Ω) : WithTop ℝ≥0 :=
  open Classical in
  if ∃ t, η t ω ∈ F then ((sInf {t | η t ω ∈ F} : ℝ≥0) : WithTop ℝ≥0) else ⊤

theorem hitTime_le_iff {η : ℝ≥0 → Ω → E} {F : Set E} {ω : Ω} (hF : IsClosed F)
    (hc : Continuous fun t => η t ω) (u : ℝ≥0) :
    hitTime η F ω ≤ u ↔ ∃ t ≤ u, η t ω ∈ F := by
  unfold hitTime
  split_ifs with h
  · have hmem := IsClosed.csInf_mem (s := {t : ℝ≥0 | η t ω ∈ F}) (hF.preimage hc) h
      (OrderBot.bddBelow _)
    refine ⟨fun hle => ⟨_, WithTop.coe_le_coe.1 hle, hmem⟩, ?_⟩
    rintro ⟨t, htu, ht⟩
    exact WithTop.coe_le_coe.2 ((csInf_le (s := {t : ℝ≥0 | η t ω ∈ F}) (OrderBot.bddBelow _) ht).trans htu)
  · exact ⟨fun hle => absurd hle (WithTop.not_top_le_coe _),
      fun ⟨t, _, ht⟩ => absurd ⟨t, ht⟩ h⟩

/-- Before the hitting time the path stays outside `F`. -/
theorem notMem_of_lt_hitTime {η : ℝ≥0 → Ω → E} {F : Set E} {ω : Ω} (hF : IsClosed F)
    (hc : Continuous fun t => η t ω) {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < hitTime η F ω) :
    η t ω ∉ F := fun h =>
  absurd ((hitTime_le_iff hF hc t).2 ⟨t, le_rfl, h⟩) (not_le.2 ht)

theorem hitTime_anti {η : ℝ≥0 → Ω → E} {F F' : Set E} {ω : Ω} (hF : IsClosed F)
    (hF' : IsClosed F') (hc : Continuous fun t => η t ω) (h : F ⊆ F') :
    hitTime η F' ω ≤ hitTime η F ω := by
  by_cases h0 : hitTime η F ω = ⊤
  · simp [h0]
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h0
  rw [← hr]
  obtain ⟨t, htr, ht⟩ := (hitTime_le_iff hF hc r).1 hr.symm.le
  exact (hitTime_le_iff hF' hc r).2 ⟨t, htr, h ht⟩

/-- If every compact time interval eventually avoids `F n`, the hitting times tend to `⊤`. -/
theorem tendsto_hitTime_top {η : ℝ≥0 → Ω → E} {F : ℕ → Set E} {ω : Ω} (hF : ∀ n, IsClosed (F n))
    (hc : Continuous fun t => η t ω)
    (h : ∀ T : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≤ T, η t ω ∉ F n) :
    Tendsto (fun n => hitTime η (F n) ω) atTop (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro T
  filter_upwards [h T] with n hn
  by_contra hlt
  obtain ⟨t, htT, ht⟩ := (hitTime_le_iff (hF n) hc T).1 (not_lt.1 hlt)
  exact hn t htT ht

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The hitting time of a closed set by a continuous adapted path is a stopping time. -/
theorem isStoppingTime_hitTime {ℱ : Filtration ℝ≥0 mΩ} {η : ℝ≥0 → Ω → E} {F : Set E}
    (hF : IsClosed F) (hc : ∀ ω, Continuous fun t => η t ω)
    (hm : ∀ t, Measurable[ℱ t] (η t)) : IsStoppingTime ℱ (hitTime η F) := by
  intro u
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have : {ω | hitTime η (∅ : Set E) ω ≤ (u : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, hitTime_le_iff isClosed_empty (hc ω), mem_empty_iff_false,
        and_false, exists_false]
    rw [this]
    exact @MeasurableSet.empty _ (ℱ u)
  obtain ⟨D, hDu, hDc, hDd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (Iic u)).exists_countable_dense_subset
  have hcont (ω : Ω) : Continuous fun t => Metric.infDist (η t ω) F :=
    (Metric.continuous_infDist_pt F).comp (hc ω)
  have key : {ω | hitTime η F ω ≤ (u : WithTop ℝ≥0)} =
      ⋂ k : ℕ, ⋃ q ∈ D, {ω | Metric.infDist (η q ω) F < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, hitTime_le_iff hF (hc ω), mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, htu, ht⟩ k
      have h0 : Metric.infDist (η t ω) F = 0 := (hF.mem_iff_infDist_zero hne).1 ht
      have hopen : IsOpen {s | Metric.infDist (η s ω) F < 1 / ((k : ℝ) + 1)} :=
        isOpen_lt (hcont ω) continuous_const
      obtain ⟨q, hqo, hqD⟩ := mem_closure_iff.1 (hDd (show t ∈ Iic u from htu)) _ hopen
        (by simpa [h0] using (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      exact ⟨q, hqD, hqo⟩
    · intro hk
      have hcomp : IsCompact (Iic u) := by
        have : Iic u = Icc 0 u := by ext; simp
        rw [this]
        exact isCompact_Icc
      obtain ⟨t0, ht0, hmin⟩ := hcomp.exists_isMinOn ⟨u, le_rfl⟩
        (hcont ω).continuousOn
      have hle : Metric.infDist (η t0 ω) F ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hε
        obtain ⟨q, hqD, hq⟩ := hk k
        have := hmin (hDu hqD)
        simp only [mem_ofPred_eq] at this
        linarith
      refine ⟨t0, ht0, ?_⟩
      exact (hF.mem_iff_infDist_zero hne).2 (le_antisymm hle Metric.infDist_nonneg)
  rw [key]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion hDc fun q hq => ?_
  have hmq : Measurable[ℱ u] fun ω => Metric.infDist (η q ω) F :=
    (Metric.continuous_infDist_pt F).measurable.comp ((hm q).mono (ℱ.mono (hDu hq)) le_rfl)
  exact hmq measurableSet_Iio

end MatrixChaos
