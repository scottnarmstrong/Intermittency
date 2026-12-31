module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # `Flat.qiholder_Dbar`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology TopologicalSpace

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

/-- The closed cube `D̄ = [-1/2, 1/2]^d` with the sup metric. -/
abbrev qiholder_Dbar (d : ℕ) := Metric.closedBall (0 : Fin d → ℝ) (1 / 2)

end QuenchedIntermittency.Flat
