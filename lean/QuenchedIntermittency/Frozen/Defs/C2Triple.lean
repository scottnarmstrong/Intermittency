module

public import SpontaneousStochasticity.Frozen.Defs.ShellSequence

/-! # `C2Triple`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The ambient space of the triples `(b, (∂_l b)_l, (∂_m ∂_l b)_{l,m})` of continuous maps on `D̄`
with values in `ℝ^{d×d}`, normed by `max(‖b‖_∞, ‖∂b‖_∞, ‖∂²b‖_∞)` (sup norms of the entries). -/
abbrev C2Triple (d : ℕ) :=
  C(Metric.closedBall (0 : Vec d) (1 / 2), Fin d → Fin d → ℝ) ×
    C(Metric.closedBall (0 : Vec d) (1 / 2), Fin d → Fin d → Fin d → ℝ) ×
      C(Metric.closedBall (0 : Vec d) (1 / 2), Fin d → Fin d → Fin d → Fin d → ℝ)

end

end QuenchedIntermittency
