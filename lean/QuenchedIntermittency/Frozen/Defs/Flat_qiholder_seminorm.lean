module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_val

/-! # `Flat.qiholder_seminorm`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

/-- The Hölder seminorm `[u]_α` of an element of `C^{0,α}(K)`. -/
@[expose] def qiholder_seminorm (u : qiHolderSpace K α) : ℝ := ‖(qiholder_val u).snd‖

end QuenchedIntermittency.Flat
