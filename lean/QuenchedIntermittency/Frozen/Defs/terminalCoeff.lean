module

public import QuenchedIntermittency.Frozen.Defs.criticalCoeff

/-! # `terminalCoeff`

Source: *Quenched intermittency*, `sections/01-statements.tex:361-365`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The terminal coefficient `Λ_t = sup {λ > 0 : Υ(λ) ≤ λΥ'(Λ_c)}` (e.order.Lambda, `01-statements.tex:364`),
defined by the source only when `Λ_c` is finite: the certificate `∃ c, Λ_c = c` is an argument, and `Υ'` is
evaluated at the real value of `Λ_c`. Extended-real supremum. -/
@[expose] def terminalCoeff [NeZero d] (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ)
    (_hΛc : ∃ c : ℝ, criticalCoeff cstar ρ hρ = (c : EReal)) : EReal :=
  let Υ := strainProfile cstar ρ hρ
  let c := (criticalCoeff cstar ρ hρ).toReal
  ⨆ (t : ℝ) (_ : 0 < t ∧ Υ t ≤ t * deriv Υ c), (t : EReal)

end

end QuenchedIntermittency
