module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_little

/-! # `Flat.qiLittleHolder`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

/-- The Banach space `X = h^{0,1/2}(D̄)` of the paper. -/
abbrev qiLittleHolder (d : ℕ) := qiholder_little d

end QuenchedIntermittency.Flat
