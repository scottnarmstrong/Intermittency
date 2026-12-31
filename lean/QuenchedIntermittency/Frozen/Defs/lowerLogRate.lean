module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `lowerLogRate`

Source: *Quenched intermittency*, `sections/01-statements.tex:229,298`. -/

public section

open Filter
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

/-- The lower logarithmic rate `liminf_N N⁻¹ log₃ x_N` (`01-statements.tex:229`), indexed as `upperLogRate`. -/
@[expose] def lowerLogRate (x : ℕ → ℝ≥0∞) : EReal :=
  liminf (fun k : ℕ ↦ ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop

end

end QuenchedIntermittency
