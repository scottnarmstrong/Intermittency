module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Vanishing of the probability of a degenerate infimum (proof of Corollary 3.8(c), `07-flat.tex:112`)

`ℙ[inf_{ξ ∈ S} q(ξ) < ε] → 0` as `ε ↓ 0` for a random function `q(ω, ·)` that is continuous and
positive on a compact `S` for almost every `ω`.  The events need not be measurable: `q` is only
asked to be a pointwise limit, on a full-measure set, of functions measurable in `ω` for each fixed
`ξ`; the outer measure of the event is then bounded through measurable supersets. -/

public section

open MeasureTheory Filter Topology Set

namespace QuenchedIntermittency.Flat

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [SecondCountableTopology X]

omit [PseudoMetricSpace X] [SecondCountableTopology X] in
/-- The measurable superset of the event `∃ x ∈ D, q ω x < ε`: `lim qk < ε` at some `x ∈ D`. -/
private theorem qievery_superset_measurable {D : Set X} (hD : D.Countable) {qk : ℕ → Ω → X → ℝ}
    (hmeas : ∀ k x, Measurable fun ω ↦ qk k ω x) (ε : ℝ) :
    MeasurableSet (⋃ x ∈ D, ⋃ k₀ : ℕ, ⋂ k ≥ k₀, {ω | qk k ω x < ε}) :=
  MeasurableSet.biUnion hD fun x _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biInter (to_countable _) fun k _ ↦ measurableSet_lt (hmeas k x) measurable_const

/-- `ℙ[∃ x ∈ S, q x < ε] → 0` as `ε ↓ 0`, when almost surely `q` is continuous and positive on the
compact `S`, and `q` is a pointwise limit, on a set `G` of full measure, of the functions `qk k`
(measurable in `ω` for each `x`). -/
theorem qievery_tendsto_measure_inf_lt {P : Measure Ω} [IsFiniteMeasure P] {S : Set X}
    (hS : IsCompact S) {G : Set Ω} (hG : P Gᶜ = 0) {q : Ω → X → ℝ} {qk : ℕ → Ω → X → ℝ}
    (hmeas : ∀ k x, Measurable fun ω ↦ qk k ω x)
    (hlim : ∀ ω ∈ G, ∀ x, Tendsto (fun k ↦ qk k ω x) atTop (𝓝 (q ω x)))
    (hcont : ∀ ω ∈ G, Continuous (q ω)) (hpos : ∀ ω ∈ G, ∀ x ∈ S, 0 < q ω x) :
    Tendsto (fun ε : ℝ ↦ P {ω | ∃ x ∈ S, q ω x < ε}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hDS, hDc, hSD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  let T : ℕ → Set Ω := fun n ↦
    ⋃ x ∈ D, ⋃ k₀ : ℕ, ⋂ k ≥ k₀, {ω | qk k ω x < 1 / ((n : ℝ) + 1)}
  have hT : ∀ n, MeasurableSet (T n) := fun n ↦ qievery_superset_measurable hDc hmeas _
  -- an `S`-point below `ε` gives a point of `D` where `qk` is eventually below `ε`
  have hsup : ∀ ω ∈ G, ∀ ε : ℝ, (∃ x ∈ S, q ω x < ε) →
      ω ∈ ⋃ x ∈ D, ⋃ k₀ : ℕ, ⋂ k ≥ k₀, {ω | qk k ω x < ε} := by
    rintro ω hω ε ⟨x, hxS, hx⟩
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.1 (hSD hxS) _
      ((hcont ω hω).continuousAt.eventually (gt_mem_nhds hx))
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hlim ω hω y).eventually (gt_mem_nhds hy))
    exact ⟨y, hyD, k₀, hk₀⟩
  let T' : ℕ → Set Ω := fun n ↦ ⋂ j ∈ Finset.range (n + 1), T j
  have hT' : ∀ n, MeasurableSet (T' n) := fun n ↦
    Finset.measurableSet_biInter _ fun j _ ↦ hT j
  have hanti : Antitone T' := fun m n hmn ↦ by
    refine biInter_subset_biInter_left fun j hj ↦ ?_
    simp only [Finset.coe_range, mem_Iio] at hj ⊢
    omega
  have hnull : P (⋂ n, T' n) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hG
    by_contra hωG
    have hωG : ω ∈ G := not_not.1 hωG
    have hn : ∀ n, ω ∈ T n := fun n ↦ by
      have := mem_iInter.1 hω n
      simp only [T', mem_iInter, Finset.mem_range] at this
      exact this n (Nat.lt_succ_self n)
    have hy : ∀ n : ℕ, ∃ y ∈ S, q ω y ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
      have := hn n
      simp only [T, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop] at this
      obtain ⟨y, hyD, k₀, hk₀⟩ := this
      exact ⟨y, hDS hyD, le_of_tendsto (hlim ω hωG y) (eventually_atTop.2 ⟨k₀, fun k hk ↦ (hk₀ k hk).le⟩)⟩
    obtain ⟨y₀, hy₀, -⟩ := hy 0
    obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn ⟨y₀, hy₀⟩ (hcont ω hωG).continuousOn
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (hpos ω hωG x₀ hx₀)
    obtain ⟨y, hyS, hyq⟩ := hy n
    exact absurd ((hmin hyS).trans_lt (hyq.trans_lt hn')) (lt_irrefl _)
  have hlimT : Tendsto (fun n ↦ P (T' n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := P) (fun n ↦ (hT' n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hnull] at this
  rw [ENNReal.tendsto_nhds_zero] at hlimT ⊢
  intro δ hδ
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hlimT δ hδ) |>.imp fun n h ↦ h n le_rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)] with ε hε'
  have hε := hε'.2
  calc P {ω | ∃ x ∈ S, q ω x < ε} ≤ P (T' n ∪ Gᶜ) := by
        refine measure_mono fun ω hω ↦ ?_
        by_cases hωG : ω ∈ G
        · refine Or.inl ?_
          simp only [T', mem_iInter, Finset.mem_range]
          intro j hj
          refine hsup ω hωG _ ?_
          obtain ⟨x, hx, hxq⟩ := hω
          refine ⟨x, hx, hxq.trans (hε.trans_le ?_)⟩
          gcongr
          exact_mod_cast Nat.lt_succ_iff.1 hj
        · exact Or.inr hωG
    _ ≤ P (T' n) + P Gᶜ := measure_union_le _ _
    _ ≤ δ := by rw [hG, add_zero]; exact hn
end QuenchedIntermittency.Flat
