module

public import SpontaneousStochasticity.Interfaces.Tight
import Mathlib.MeasureTheory.Measure.Continuity

/-! # The threshold event along the sequence of viscosities -/

public section

namespace SpontaneousStochasticity.Tight

open Filter MeasureTheory Set Homogenization
open Interfaces.Tight
open scoped ENNReal

/-- A common probability lower bound on measurable events passes to their
limsup. This is the complements form of Fatou's argument in §7.3. -/
private theorem measure_frequently_ge {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    [(atTop : Filter ι).IsCountablyGenerated] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    MeasurableSet {j | ∃ᶠ i in atTop, j ∈ E i} ∧
      limsup (fun i => μ (E i)) atTop ≤ μ {j | ∃ᶠ i in atTop, j ∈ E i} := by
  let U (i : ι) := ⋃ k : ι, ⋃ _ : i ≤ k, E k
  have hU (i : ι) : MeasurableSet (U i) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hE k
  have hanti : Antitone U := by
    intro i j hij x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨hjk, hk⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hij.trans hjk, hk⟩⟩
  suffices {j | ∃ᶠ i in atTop, j ∈ E i} = ⋂ i, U i by
    rw [this, hanti.measure_iInter (fun i => (hU i).nullMeasurableSet)
      ⟨Classical.choice ‹Nonempty ι›, measure_ne_top _ _⟩]
    refine ⟨MeasurableSet.iInter hU, le_iInf fun i => limsup_le_of_le ?_ ?_⟩
    · exact isCobounded_le_of_bot
    · filter_upwards [eventually_ge_atTop i] with k hik
      exact measure_mono fun _ hx => mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hik, hx⟩⟩
  ext j
  simp only [mem_ofPred_eq, frequently_atTop, mem_iInter, U, mem_iUnion, exists_prop]

/-- The probability estimate in §7.3 for the intersection of the common
full events with the infinitely frequent threshold event. -/
theorem tight_threshold_event_measure {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (gamma : ℝ) (cc : Set (ShellSequence d)) (hcc : MeasurableSet cc)
    (hcc₁ : P.toMeasure cc = 1)
    (D : {r : ℝ // 0 < r} → ℤ → Vec d → Set (ShellSequence d))
    (S : {r : ℝ // 0 < r} → ℤ → Vec d → ShellSequence d → ℝ≥0∞)
    (u₀ : ℝ) (m n : ℤ) (z : Vec d) (p : ℝ≥0∞)
    (hD : ∀ nu, MeasurableSet (D nu m z) ∧ P.toMeasure (D nu m z) = 1)
    (hS : ∀ nu, Measurable (S nu m z) ∧ p ≤
      P.toMeasure {j | S nu m z j ≤ ENNReal.ofReal (u₀ * (3 : ℝ) ^ (m - n))}) :
    MeasurableSet (tightnessExitEvent gamma cc D S u₀ m n z) ∧
      let nu (l : ℕ+) : {r : ℝ // 0 < r} :=
        ⟨(2 : ℝ) ^ (-(l.val : ℤ)) * (3 : ℝ) ^ (gamma * n), by positivity⟩
      let q := limsup (fun l : ℕ+ => P.toMeasure
        {j | S (nu l) m z j ≤ ENNReal.ofReal (u₀ * (3 : ℝ) ^ (m - n))}) atTop
      p ≤ q ∧ q ≤ P.toMeasure (tightnessExitEvent gamma cc D S u₀ m n z) := by
  let nu (l : ℕ+) : {r : ℝ // 0 < r} :=
    ⟨(2 : ℝ) ^ (-(l.val : ℤ)) * (3 : ℝ) ^ (gamma * n), by positivity⟩
  let E (l : ℕ+) := {j | S (nu l) m z j ≤ ENNReal.ofReal (u₀ * (3 : ℝ) ^ (m - n))}
  let F := {j | ∃ᶠ l : ℕ+ in atTop, j ∈ E l}
  let G := cc ∩ ⋂ l : ℕ+, D (nu l) m z
  have hG : MeasurableSet G := hcc.inter (MeasurableSet.iInter fun l => (hD (nu l)).1)
  have hGae : ∀ᵐ j ∂P.toMeasure, j ∈ G := by
    have hc := (mem_ae_iff_prob_eq_one hcc).mpr hcc₁
    have hDae (l : ℕ+) := (mem_ae_iff_prob_eq_one (hD (nu l)).1).mpr (hD (nu l)).2
    filter_upwards [hc, ae_all_iff.mpr hDae] with j hj hDj
    exact ⟨hj, mem_iInter.mpr hDj⟩
  obtain ⟨hF, hFtail⟩ := measure_frequently_ge P.toMeasure E
    (fun l => measurableSet_le (hS (nu l)).1 measurable_const)
  let q := limsup (fun l : ℕ+ => P.toMeasure (E l)) atTop
  change MeasurableSet (G ∩ F) ∧ p ≤ q ∧ q ≤ P.toMeasure (G ∩ F)
  refine ⟨hG.inter hF, ?_, hFtail.trans_eq ?_⟩
  · apply le_limsup_of_le (by isBoundedDefault)
    intro b hb
    obtain ⟨l, hl⟩ := hb.exists
    exact (hS (nu l)).2.trans hl
  · apply measure_congr
    filter_upwards [hGae] with j hj
    exact propext (and_iff_right hj).symm

end SpontaneousStochasticity.Tight
