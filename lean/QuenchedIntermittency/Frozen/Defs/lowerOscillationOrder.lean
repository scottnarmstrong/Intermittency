module

public import AnomalousScaling.Prelim.Shared.WindowCoord
public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `lowerOscillationOrder`

Source: *Quenched intermittency*, `sections/01-statements.tex:333`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `ϑ^-_ξ(x)` (`01-statements.tex:333`): the lower limit, as `r ↓ 0`, of `log O_ξ(x,r) / log r`,
where `O_ξ(x,r) = ‖u_ξ − (u_ξ)_{B(x,r)}‖_{L̲²(B(x,r))}`, `u_ξ = inviscidSolution 0 ξ ω`, and
`B(x,r) = x + (−r, r)^d` is the sup-norm ball (`Metric.ball` on `Vec d`). The arguments are the
source's domain: a unit slope `ξ`, a point `x ∈ D = □₀`, and the certificate that `u_ξ` is square
integrable on `B(x,r)` for all small `r > 0` (almost-sure continuity of `u_ξ` supplies it), so that
the mean and the `L̲²` norm have their meaning on the balls the filter sees. In `EReal`, with
`log 0 = −∞`: on `0 < r < 1`, `log 0 / log r = +∞`, the source's convention
(`01-statements.tex:333`). -/
@[expose] def lowerOscillationOrder [NeZero d] (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1)
    (ω : ℤ → ShellField d) (x : Vec d) (_hx : x ∈ cube (0 : Vec d) 0)
    (_hu : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      MemLp (inviscidSolution 0 ξ ω) 2 (volume.restrict (Metric.ball x r))) : EReal :=
  let u := inviscidSolution 0 ξ ω
  liminf (fun r : ℝ ↦ ENNReal.log (ENNReal.ofReal (Algsuperdiff.Section4.Support.normalizedL2On
      (Metric.ball x r) fun y ↦ u y - volumeAverage (Metric.ball x r) u)) / (Real.log r : EReal))
    (𝓝[>] 0)

end

end QuenchedIntermittency
