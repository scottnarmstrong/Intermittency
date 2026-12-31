module

public import IntermittentField.Frozen.Defs.SamplingTree

/-! # `SamplingTree.prescribedCount`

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

open Classical in
/-- The number `a` of prescribed rules on the path from the root to `v`. -/
@[expose] def prescribedCount (S : SamplingTree d V) (v : Fin V) : ℕ :=
  ((Finset.range (Nat.find (S.reach_root v))).filter fun k ↦
    (S.addr (S.parent^[k] v)).isSome).card

end SamplingTree

end

end IntermittentField
