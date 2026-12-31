module

public import AnomalousScaling.Frozen.Defs.completion
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import QuenchedIntermittency.Lower.Bad.Counting

/-! # Counting independent failures (Section 14.1, Step 2c)

At least `r` of `k` independent events of probability at most `q` occur with probability at most
`2^k q^r`, for events of completed `σ`-algebras. -/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

open Classical in
theorem measure_failures_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    (hind : iIndep (fun i ↦ completion μ (m i)) μ) {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet[completion μ (m i)] (E i)) {q : ℝ≥0∞} (hq : ∀ i, μ (E i) ≤ q) (r : ℕ) :
    μ {ω | r ≤ (Finset.univ.filter fun i : ι ↦ ω ∈ E i).card} ≤ 2 ^ Fintype.card ι * q ^ r := by
  have hle (i : ι) : completion μ (m i) ≤
      (NullMeasurableSpace.instMeasurableSpace : MeasurableSpace (NullMeasurableSpace Ω μ)) :=
    sup_le (fun s hs ↦ (hm i s hs).nullMeasurableSet)
      (MeasurableSpace.generateFrom_le fun s hs ↦ NullMeasurableSet.of_null hs)
  let F (i : ι) : Set Ω := toMeasurable μ (E i)
  have hEF (i : ι) : E i =ᵐ[μ] F i := (NullMeasurableSet.toMeasurable_ae_eq (hle i _ (hE i))).symm
  have hF' (i : ι) : MeasurableSet (F i) := measurableSet_toMeasurable _ _
  have hI : iIndepSet F μ := (iIndepSet_iff_meas_biInter hF').2 fun s ↦ by
    have h := (iIndep_iff _ _).1 hind s (f := E) fun i _ ↦ hE i
    have he : (⋂ i ∈ s, F i : Set Ω) =ᵐ[μ] ⋂ i ∈ s, E i := by
      filter_upwards [ae_all_iff.2 hEF] with ω hω
      have hω' : ∀ i, (ω ∈ E i) = (ω ∈ F i) := hω
      change (ω ∈ ⋂ i ∈ s, F i) = (ω ∈ ⋂ i ∈ s, E i)
      simp only [Set.mem_iInter, hω']
    rw [measure_congr he, h]
    exact Finset.prod_congr rfl fun i _ ↦ measure_congr (hEF i)
  refine le_trans (measure_mono_ae ?_) (QuenchedIntermittency.qilowB_failure_count hF' hI
    (fun i ↦ (measure_congr (hEF i)).symm.trans_le (hq i)) r)
  filter_upwards [ae_all_iff.2 hEF] with ω hω h
  have : ∀ i, (ω ∈ E i) = (ω ∈ F i) := hω
  change r ≤ _
  simpa only [← this] using h

end ScalarMultifractal.One.Blocks
