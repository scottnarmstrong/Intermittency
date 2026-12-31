module

public import QuenchedIntermittency.Frozen.Defs.Flat_qiHolderSpace

/-! # `Flat.qiholder_val`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

/-- The pair `(u, q)` underlying an element of `C^{0,α}(K)`. -/
@[expose] def qiholder_val (u : qiHolderSpace K α) :
    WithLp 1 ((K →ᵇ ℝ) × (qiholder_Pairs K →ᵇ ℝ)) :=
  Subtype.val (p := (· ∈ qiholder_graph K α)) u

end QuenchedIntermittency.Flat
