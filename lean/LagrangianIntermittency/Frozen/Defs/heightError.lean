module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # `heightError`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:56-61`. -/

public section

open Filter
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `B_R(H) = min {(1 + R) H, H + ½ log (1 + R)}` (`01-statements.tex:59`, `e.height.BR`; used for
`R, H ≥ 0`). -/
@[expose] def heightError (R H : ℝ) : ℝ :=
  min ((1 + R) * H) (H + 1 / 2 * Real.log (1 + R))

end

end LagrangianIntermittency
