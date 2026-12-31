module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_smooth

/-! # `Flat.qiholder_little`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

/-- `h^{0,1/2}(D̄)`: the closure of the smooth functions in `C^{0,1/2}(D̄)`. -/
@[expose] def qiholder_little (d : ℕ) :
    Submodule ℝ (qiHolderSpace (qiholder_Dbar d) (1 / 2)) :=
  (qiholder_smooth d).topologicalClosure

end QuenchedIntermittency.Flat
