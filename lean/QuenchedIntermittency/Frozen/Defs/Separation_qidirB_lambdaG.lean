module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # `Separation.qidirB_lambdaG`

Source: *Quenched intermittency*, `sections/08-separation.tex:36-39`. -/

public section

open Filter Topology

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- `λ_G = (c_G log 3/(d+2))^{1/2}` (`e.sep.strain`, `08-separation.tex:35`). -/
@[expose] noncomputable def qidirB_lambdaG (d : ℕ) (cG : ℝ) : ℝ :=
  Real.sqrt (cG * Real.log 3 / ((d : ℝ) + 2))

end QuenchedIntermittency.Separation
