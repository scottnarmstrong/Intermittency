module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # A bounded subsequence from a uniform tail bound (SS10:508)

If integer-valued `X_i` satisfy `P{N ≤ X_i} ≤ δ N` for all `i` with `δ N → 0`, then almost surely
`liminf_i X_i < ∞`: some `N` and a strictly increasing `φ` have `X_{φ k} ≤ N` for every `k`. The
bound is a tail *probability*, so no expectation is used: `P(liminf_i {N ≤ X_i}) ≤ δ N`. -/

public section

open MeasureTheory Filter Set

namespace LagrangianIntermittency

/-- `P(∀ᶠ i, N ≤ X_i) ≤ δ N` when `P{N ≤ X_i} ≤ δ N` for every `i`. -/
private theorem lrevent_liminf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℕ) (N : ℕ) (δ : ENNReal) (h : ∀ i, μ {j | N ≤ X i j} ≤ δ) :
    μ {j | ∀ᶠ i in atTop, N ≤ X i j} ≤ δ := by
  have hset : {j | ∀ᶠ i in atTop, N ≤ X i j} = ⋃ k, ⋂ i ∈ Ici k, {j | N ≤ X i j} := by
    ext j; simp [eventually_atTop]
  rw [hset]
  have hmono : Monotone fun k : ℕ => ⋂ i ∈ Ici k, {j | N ≤ X i j} := fun a b hab =>
    iInter₂_mono' fun i hi => ⟨i, Ici_subset_Ici.2 hab hi, subset_rfl⟩
  rw [hmono.measure_iUnion]
  exact iSup_le fun k => (measure_mono (iInter₂_subset k (Set.mem_Ici.2 le_rfl))).trans (h k)

/-- Almost surely some `N` has `X_i ≤ N` along a strictly increasing sequence of indices, given a
uniform tail bound `P{N ≤ X_i} ≤ δ N` with `δ N → 0`. -/
theorem lrevent_subseq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℕ) (δ : ℕ → ENNReal) (hδ : Tendsto δ atTop (nhds 0))
    (htail : ∀ i N, μ {j | N ≤ X i j} ≤ δ N) :
    ∀ᵐ j ∂μ, ∃ N : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, X (φ k) j ≤ N := by
  have hnull : μ (⋂ N : ℕ, {j | ∀ᶠ i in atTop, N ≤ X i j}) = 0 := by
    refine le_antisymm (ge_of_tendsto' hδ fun N => ?_) zero_le
    exact (measure_mono (iInter_subset _ N)).trans (lrevent_liminf_le X N _ (htail · N))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with j hj
  simp only [mem_iInter, mem_ofPred_eq, not_forall, not_eventually] at hj
  obtain ⟨N, hN⟩ := hj
  obtain ⟨φ, hφ, hφN⟩ := extraction_of_frequently_atTop (P := fun i => X i j < N)
    (by simpa only [not_le] using hN)
  exact ⟨N, φ, hφ, fun k => (hφN k).le⟩

end LagrangianIntermittency
