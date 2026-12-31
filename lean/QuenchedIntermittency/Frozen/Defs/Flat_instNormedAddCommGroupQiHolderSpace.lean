module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiHolderSpace

/-! # `Flat.instNormedAddCommGroupQiHolderSpace`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

instance instNormedAddCommGroupQiHolderSpace : NormedAddCommGroup (qiHolderSpace K α) :=
  inferInstanceAs (NormedAddCommGroup (qiholder_graph K α))

end QuenchedIntermittency.Flat
