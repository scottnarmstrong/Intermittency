module

public import QuenchedIntermittency.Frozen.Defs.restrictShell

/-! # `topShellSum`

Source: *Quenched intermittency*, `sections/01-statements.tex:169-174`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `𝐊_L = ∑_{n=−L+1}^{0} 𝐣_n|_{D̄}` (e.AN), for the realization `ω` of the shells. -/
@[expose] def topShellSum (L : ℕ) (ω : ℤ → ShellField d) : SkewC2 d :=
  ∑ n ∈ Finset.range L, restrictShell (ω (-(n : ℤ)))

end

end QuenchedIntermittency
