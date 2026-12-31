module

public import Mathlib.Topology.MetricSpace.Defs

/-! # `Flat.qiholder_Pairs`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

/-- The pairs of distinct points of `K`, on which the difference quotients live. -/
abbrev qiholder_Pairs (K : Type*) := {p : K × K // p.1 ≠ p.2}

end QuenchedIntermittency.Flat
