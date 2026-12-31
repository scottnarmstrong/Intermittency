module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_toBCF

/-! # `Flat.instCoeFunQiHolderSpaceForallReal`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

instance instCoeFunQiHolderSpaceForallReal : CoeFun (qiHolderSpace K α) fun _ ↦ K → ℝ := ⟨fun u ↦ qiholder_toBCF u⟩

end QuenchedIntermittency.Flat
