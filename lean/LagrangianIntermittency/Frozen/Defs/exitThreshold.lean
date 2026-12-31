module

public import AnomalousScaling.Exports.LagrangianP2
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import SpontaneousStochasticity.Frozen.Defs.ShellSequence

/-! # `exitThreshold`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:522`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The random threshold `Ξ_i(z) = 3^{max{Y_i(τ_z ω), Y_i(−τ_z ω)}}` of Proposition 4.5
(`01-statements.tex:522`), with `Y_i = Y_i(ε)` the scale of ABK26 Proposition 5.2 for the event `Q`
with constants `Creg, CA` (`percolationScaleTotal`); `1` off ABK's carrier `LowerTailGood`. -/
@[expose] def exitThreshold (M : ABKModel d) (Creg CA ε : ℝ) (i : ℤ) (z : Vec d)
    (ω : ℤ → ShellField d) : ℝ :=
  by classical exact
    if h : Cutoff.LowerTailGood ω then
      (3 : ℝ) ^ (max (percolationScaleTotal M Creg CA i ε (Cutoff.translateCutoffSample z ⟨ω, h⟩))
        (percolationScaleTotal M Creg CA i ε
          (Cutoff.negateCutoffSample (Cutoff.translateCutoffSample z ⟨ω, h⟩))))
    else 1

end

end LagrangianIntermittency
