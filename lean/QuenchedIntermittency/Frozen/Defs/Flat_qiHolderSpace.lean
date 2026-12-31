module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_graph

/-! # `Flat.qiHolderSpace`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

/-- The Hölder space `C^{0,α}(K)` with the norm `‖u‖_∞ + [u]_α`. It is a type synonym of the
submodule `qiholder_graph`, so that there is a single path to its algebraic and normed
structures. -/
@[expose] def qiHolderSpace (K : Type*) [MetricSpace K] (α : ℝ) : Type _ := qiholder_graph K α

end QuenchedIntermittency.Flat
