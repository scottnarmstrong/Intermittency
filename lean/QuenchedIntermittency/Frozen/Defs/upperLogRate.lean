module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `upperLogRate`

Source: *Quenched intermittency*, `sections/01-statements.tex:229,298`. -/

public section

open Filter
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

/-- The upper logarithmic rate `limsup_N N⁻¹ log₃ x_N` of a sequence of nonnegative numbers indexed
by the depth `N = m − n` (`01-statements.tex:229`). The term `x k` is the one of depth `N = k + 2`;
`log 0 = −∞`, in `EReal`, as in the theorems (`separation`). -/
@[expose] def upperLogRate (x : ℕ → ℝ≥0∞) : EReal :=
  limsup (fun k : ℕ ↦ ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop

end

end QuenchedIntermittency
