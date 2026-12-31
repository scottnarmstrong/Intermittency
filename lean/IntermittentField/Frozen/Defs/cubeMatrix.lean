module

public import AnomalousScaling.Frozen.Defs.cubeAverage

/-! # `cubeMatrix`

Source: *The intermittent field*, `sections/01-statements.tex:31-54`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝔹_{V,Q}` for `V = z + □_s` (`z ∈ ℝ^d`) and `Q ⊆ V` (equation (2.4), `e.cells.B`,
`01-statements.tex:39`): the matrix whose `k`-th column is AZ's
`cubeAverage … Q e_k = ⨍_Q ∇F(V, e_k, 0; a_s)`. -/
@[expose] def cubeMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (s : ℤ) (z : Vec d) (Q : Set (Vec d))
    (ω : ℤ → ShellField d) : Mat d :=
  Matrix.of fun i k ↦ cubeAverage hν s z ω Q (Pi.single k 1) i

end

end IntermittentField
