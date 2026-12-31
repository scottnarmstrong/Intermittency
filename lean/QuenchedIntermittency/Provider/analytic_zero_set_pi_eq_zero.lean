module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Analytic.Constructions
import QuenchedIntermittency.Flat.Atomless.Null

/-! # Analytic zero sets under finite products of atomless laws -/

public section

open MeasureTheory Set

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Lemma 9.3: zeros of a nonzero analytic function under a finite product of atomless laws. -/
theorem analytic_zero_set_pi_eq_zero (N : ℕ) (_hN : 1 ≤ N)
    (ρ : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)]
    [∀ i, NullSingletonClass (ρ i)] (g : (Fin N → ℝ) → ℝ)
    (hg : AnalyticOnNhd ℝ g univ) (hne : ∃ t, g t ≠ 0) :
    (Measure.pi ρ) {t | g t = 0} = 0 := by
  refine Flat.Atomless.qiatomless_null ρ (fun i x ↦ measure_singleton x) g
    hg.continuous.measurable ?_ hne
  intro t i s _
  refine (hg _ (mem_univ _)).comp (analyticAt_pi_iff.mpr fun j ↦ ?_)
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact analyticAt_id
  · simpa only [Function.update_of_ne h] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ t j) s)

end

end QuenchedIntermittency.Provider
