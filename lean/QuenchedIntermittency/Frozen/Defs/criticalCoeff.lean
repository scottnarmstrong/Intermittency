module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import QuenchedIntermittency.Frozen.Defs.strainProfile

/-! # `criticalCoeff`

Source: *Quenched intermittency*, `sections/01-statements.tex:362-365`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The critical coefficient `Λ_c = sup {λ > 0 : λΥ'(λ) − Υ(λ) < d}` (e.order.Lambda,
`01-statements.tex:363`), `Υ'` the derivative, as an extended-real supremum (`+∞` if the set is unbounded, `⊥`
if empty). Theorem 3.19(a) states that it is a finite positive real. -/
@[expose] def criticalCoeff [NeZero d] (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ) : EReal :=
  let Υ := strainProfile cstar ρ hρ
  ⨆ (t : ℝ) (_ : 0 < t ∧ t * deriv Υ t - Υ t < d), (t : EReal)

end

end QuenchedIntermittency
