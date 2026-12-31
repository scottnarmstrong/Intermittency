module

public import AnomalousScaling.Frozen.Defs.cube

/-! # `CubePair`

Source: *The intermittent field*, `sections/03-block.tex:21-30`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- A cube `V = z + □_s` (`z ∈ ℝ^d`) with a cube `Q = q + □_k ⊆ V`: the index set of the
family `(𝔹_{V,Q})_{V,Q}` of Lemma 6.1. -/
@[expose] def CubePair (d : ℕ) : Type :=
  {c : (Vec d × ℤ) × (Vec d × ℤ) // cube c.2.1 c.2.2 ⊆ cube c.1.1 c.1.2}

end

end IntermittentField
