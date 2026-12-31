module

import QuenchedIntermittency.Provider.spatialAvg_eq_cellGradientSum
public import LagrangianIntermittency.Frozen.Defs.cellGradientSum
public import QuenchedIntermittency.Frozen.Defs.spatialAvg

/-! # `spatialAvg_eq_cellGradientSum`

Source: *Quenched intermittency*, `sections/01-statements.tex:49-54`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- One carrier: *Quenched intermittency*'s spatial average is `3^{p(m−n)}` times *Lagrangian intermittency*'s
`cellGradientSum` (*Lagrangian intermittency*, `01-statements.tex:301`: the same cells, the same `cubeMatrix`, with
the factor `3^{−(m−n)}` inside the power). -/
theorem spatialAvg_eq_cellGradientSum (M : ABKModel d) (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    spatialAvg M p m n hl ξ ω =
      ((3 : ℝ) ^ (m - n)) ^ p * cellGradientSum M p m n ξ ω :=
  by exact QuenchedIntermittency.Provider.spatialAvg_eq_cellGradientSum M p m n hl ξ ω

end

end QuenchedIntermittency
