module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import IntermittentField.Frozen.Defs.SamplingTree_kernel

/-! # `SamplingTree.IsSamplingLaw`

Source: *The intermittent field*, `sections/01-statements.tex:280-282`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

namespace SamplingTree

variable {V : ℕ}

/-- The law of the sampled cells (Definition 3.5): `π` is a law on the families `(q_v)_v`, the cell
of `v` being `3^{s(v)} q_v + □_{s(v)}`, with `π{q} = ∏_v kernel q v` (the cells of the children
of a vertex are conditionally independent given the cells of the vertices not below them). -/
@[expose] def IsSamplingLaw (S : SamplingTree d V) (π : PMF (Fin V → Fin d → ℤ)) : Prop :=
  ∀ q, π q = ∏ w, S.kernel q w

end SamplingTree

end

end IntermittentField
