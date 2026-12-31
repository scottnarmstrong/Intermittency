module

public import QuenchedIntermittency.Frozen.Defs.Flat_instNormedAddCommGroupQiHolderSpace

/-! # `Flat.instNormedSpaceRealQiHolderSpace`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

instance instNormedSpaceRealQiHolderSpace : NormedSpace ℝ (qiHolderSpace K α) :=
  inferInstanceAs (NormedSpace ℝ (qiholder_graph K α))

end QuenchedIntermittency.Flat
