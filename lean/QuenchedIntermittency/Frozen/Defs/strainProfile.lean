module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QuenchedIntermittency.Frozen.Defs.IsModelZeroShellLaw
public import QuenchedIntermittency.Frozen.Defs.axialStrain

/-! # `strainProfile`

Source: *Quenched intermittency*, `sections/01-statements.tex:356-361`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The profile `Υ(λ) = log₃ E[e^{λ𝖷}]` (e.order.strain, `01-statements.tex:359`), `λ ∈ ℝ`, of a model
zero-shell law `ρ`. On this domain `E e^{λ𝖷}` is finite and positive for every `λ` (Gaussian tails of `𝖷`, Or.
Step 1(i), `axialStrain_properties`), so the real logarithm has its meaning. -/
@[expose] def strainProfile [NeZero d] (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ) (t : ℝ) : ℝ :=
  Real.logb 3 (∫ j, Real.exp (t * axialStrain cstar hρ.1.1 j) ∂ρ.toMeasure)

end

end QuenchedIntermittency
