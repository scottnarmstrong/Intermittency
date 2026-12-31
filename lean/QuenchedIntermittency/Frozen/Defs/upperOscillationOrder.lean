module

public import AnomalousScaling.Prelim.Shared.WindowCoord
public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `upperOscillationOrder`

Source: *Quenched intermittency*, `sections/01-statements.tex:333`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `ϑ^+_ξ(x)` (`01-statements.tex:333`): the upper limit of the same quotient, on the same domain. -/
@[expose] def upperOscillationOrder [NeZero d] (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1)
    (ω : ℤ → ShellField d) (x : Vec d) (_hx : x ∈ cube (0 : Vec d) 0)
    (_hu : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      MemLp (inviscidSolution 0 ξ ω) 2 (volume.restrict (Metric.ball x r))) : EReal :=
  let u := inviscidSolution 0 ξ ω
  limsup (fun r : ℝ ↦ ENNReal.log (ENNReal.ofReal (Algsuperdiff.Section4.Support.normalizedL2On
      (Metric.ball x r) fun y ↦ u y - volumeAverage (Metric.ball x r) u)) / (Real.log r : EReal))
    (𝓝[>] 0)

end

end QuenchedIntermittency
