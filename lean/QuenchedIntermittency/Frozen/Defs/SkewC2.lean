module

public import QuenchedIntermittency.Frozen.Defs.skewC2Submodule

/-! # `SkewC2`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The Banach space `𝓑 = C²(D̄; ℝ^{d×d}_skew)` of (e.AN.space). -/
abbrev SkewC2 (d : ℕ) := skewC2Submodule d

end

end QuenchedIntermittency
