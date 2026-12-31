module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiLittleHolder

/-! # `Flat.instCoeFunSubtypeQiHolderSpaceElemForallFinRealQiholder_DbarHDivOfNatMemSubmoduleQiLittleHolderForall`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

instance instCoeFunSubtypeQiHolderSpaceElemForallFinRealQiholder_DbarHDivOfNatMemSubmoduleQiLittleHolderForall : CoeFun (qiLittleHolder d) fun _ ↦ qiholder_Dbar d → ℝ :=
  ⟨fun u ↦ qiholder_toBCF u.1⟩

end QuenchedIntermittency.Flat
