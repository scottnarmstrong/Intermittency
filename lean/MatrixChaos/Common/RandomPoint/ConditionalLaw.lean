module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Independence from fixed conditional laws -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

namespace MatrixChaos

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If each increment is measurable at the next time and has a fixed law against every
bounded test of the past, then the increments are independent and have those laws. -/
theorem iIndepFun_of_condLaw_eq {G : Type*} [PseudoMetricSpace G]
    [MeasurableSpace G] [BorelSpace G] {𝒢 : Filtration ℕ mΩ}
    {ξ : ℕ → Ω → G} {μ : ℕ → Measure G}
    (hξ : ∀ k, Measurable[𝒢 (k + 1)] (ξ k))
    (hLaw : ∀ k (f : G →ᵇ ℝ) (H : Ω → ℝ), Measurable[𝒢 k] H →
      (∃ C : ℝ, ∀ ω, ‖H ω‖ ≤ C) →
      (∫ ω, H ω * f (ξ k ω) ∂P) = (∫ ω, H ω ∂P) * ∫ z, f z ∂μ k)
    (N : ℕ) :
    iIndepFun (fun k : Fin N => ξ k) P ∧ ∀ k : Fin N, P.map (ξ k) = μ k := by
  classical
  have hm (k : ℕ) : Measurable (ξ k) := (hξ k).mono (𝒢.le _) le_rfl
  have hμ (k : ℕ) : IsProbabilityMeasure (μ k) := by
    have h := hLaw k (BoundedContinuousFunction.const G (1 : ℝ)) (fun _ => 1)
      measurable_const ⟨1, fun _ => norm_one.le⟩
    change (∫ _ : Ω, (1 : ℝ) * 1 ∂P) = (∫ _ : Ω, (1 : ℝ) ∂P) *
      ∫ _ : G, (1 : ℝ) ∂μ k at h
    exact isProbabilityMeasure_iff_real.2 (by simpa [integral_const] using h.symm)
  have hmap (k : ℕ) (s : Set Ω) (hs : MeasurableSet[𝒢 k] s) :
      (P.restrict s).map (ξ k) = P s • μ k := by
    let := hμ k
    let : IsFiniteMeasure ((P.restrict s).map (ξ k)) := Measure.isFiniteMeasure_map _ _
    let : IsFiniteMeasure (P s • μ k) :=
      (μ k).smul_finite (measure_ne_top P s)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have h := hLaw k f (s.indicator fun _ => 1) (measurable_const.indicator hs)
      ⟨1, fun ω => by
        by_cases hω : ω ∈ s <;> simp [hω]⟩
    have hweight : (fun ω => s.indicator (fun _ => (1 : ℝ)) ω * f (ξ k ω)) =
        s.indicator (fun ω => f (ξ k ω)) := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    have hs' : MeasurableSet s := 𝒢.le k s hs
    rw [hweight, integral_indicator hs', integral_indicator hs', integral_const,
      measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one] at h
    rw [integral_map (hm k).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_smul_measure, smul_eq_mul]
    exact h
  have hlaw (k : ℕ) : P.map (ξ k) = μ k := by
    simpa using hmap k univ MeasurableSet.univ
  refine ⟨?_, fun k => hlaw k⟩
  suffices hi : iIndepFun ξ P from hi.precomp Fin.val_injective
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S hlt ih =>
    intro hsets
    have hnot : k ∉ S := fun hk => (lt_irrefl k) (hlt k hk)
    have hk : MeasurableSet (sets k) := hsets k (Finset.mem_insert_self k S)
    have hS (i : ℕ) (hi : i ∈ S) : MeasurableSet (sets i) :=
      hsets i (Finset.mem_insert_of_mem hi)
    let s := ⋂ i ∈ S, ξ i ⁻¹' sets i
    have hs : MeasurableSet[𝒢 k] s :=
      S.measurableSet_biInter fun i hi => 𝒢.mono (Nat.succ_le_of_lt (hlt i hi)) _
        (hξ i (hS i hi))
    have hstep := congrArg (fun ν : Measure G => ν (sets k)) (hmap k s hs)
    have hpre := hm k hk
    simp only [Measure.map_apply (hm k) hk, Measure.restrict_apply hpre,
      Measure.smul_apply, smul_eq_mul] at hstep
    rw [← hlaw k, Measure.map_apply (hm k) hk] at hstep
    rw [Finset.set_biInter_insert, Finset.prod_insert hnot, mul_comm, hstep, ih hS]

end MatrixChaos
