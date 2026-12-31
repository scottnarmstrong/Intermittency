module

public import QuenchedIntermittency.Frozen.Defs.Flat_instCompleteSpaceQiHolderSpace
public import QuenchedIntermittency.Frozen.Defs.Flat_qiLittleHolder

/-! # `Flat.instCompleteSpaceSubtypeQiHolderSpaceElemForallFinRealQiholder_DbarHDivOfNatMemSubmoduleQiLittleHolder`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

instance instCompleteSpaceSubtypeQiHolderSpaceElemForallFinRealQiholder_DbarHDivOfNatMemSubmoduleQiLittleHolder : CompleteSpace (qiLittleHolder d) :=
  (qiholder_smooth d).isClosed_topologicalClosure.completeSpace_coe

end QuenchedIntermittency.Flat
