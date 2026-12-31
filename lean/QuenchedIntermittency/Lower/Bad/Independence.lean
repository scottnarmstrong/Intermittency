module

public import AnomalousScaling.Prelim.Pullback.Independence
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Weighted.Sigma.Independence
import Mathlib.Data.Finset.Max

/-! # Independence of far-region events

Step 3 of Theorem 3.1 uses independence from the joint past, rather than
pairwise independence of events. Finite-range independence can be applied
against the union of the earlier regions when the cutoff is common.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency

/-- A measurable sequence of events is jointly independent if each event
is independent of a σ-algebra containing all the earlier events. -/
theorem qilowB_indep_of_past {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (current past : ι → MeasurableSpace Ω)
    (hcur : ∀ i, MeasurableSet[current i] (E i))
    (hpast : ∀ j i, j < i → MeasurableSet[past i] (E j))
    (hind : ∀ i, Indep (current i) (past i) μ) :
    iIndepSet E μ := by
  classical
  rw [iIndepSet_iff_meas_biInter hE]
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hi ih =>
    have hnot : i ∉ S := fun h ↦ (lt_irrefl i) (hi i h)
    have hS : MeasurableSet[past i] (⋂ j ∈ S, E j) :=
      S.measurableSet_biInter fun j hj ↦ hpast j i (hi j hj)
    rw [Finset.set_biInter_insert, Finset.prod_insert hnot,
      (Indep_iff _ _ _).1 (hind i) _ _ (hcur i) hS, ih]


end QuenchedIntermittency
