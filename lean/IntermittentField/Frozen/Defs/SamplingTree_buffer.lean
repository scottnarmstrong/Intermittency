module

public import IntermittentField.Frozen.Defs.SamplingTree

/-! # `SamplingTree.buffer`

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

/-- The buffer `K₁ = max {s(v) − s(w) : w prescribed, v its parent}` (`0` if no rule is
prescribed). -/
@[expose] def buffer (S : SamplingTree d V) : ℕ :=
  (Finset.univ.filter fun w ↦ (S.addr w).isSome).sup fun w ↦
    (S.scale (S.parent w) - S.scale w).toNat

end SamplingTree

end

end IntermittentField
