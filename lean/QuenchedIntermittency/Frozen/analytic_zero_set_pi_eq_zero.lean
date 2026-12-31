module

import QuenchedIntermittency.Provider.analytic_zero_set_pi_eq_zero
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # `analytic_zero_set_pi_eq_zero`

Source: *Quenched intermittency*, `sections/07-flat.tex:82-84`. -/

public section

open MeasureTheory Filter Set Topology TopologicalSpace Matrix
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

/-- Lemma 9.3: zeros of a nonzero analytic function under a finite product of atomless laws. -/
theorem analytic_zero_set_pi_eq_zero (N : ℕ) (_hN : 1 ≤ N)
    (ρ : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)]
    [∀ i, NullSingletonClass (ρ i)] (g : (Fin N → ℝ) → ℝ)
    (hg : AnalyticOnNhd ℝ g univ) (hne : ∃ t, g t ≠ 0) :
    (Measure.pi ρ) {t | g t = 0} = 0 :=
  by exact QuenchedIntermittency.Provider.analytic_zero_set_pi_eq_zero N _hN ρ g hg hne

end

end QuenchedIntermittency
