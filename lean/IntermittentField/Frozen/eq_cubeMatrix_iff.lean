module

import IntermittentField.Provider.eq_cubeMatrix_iff
public import IntermittentField.Frozen.Defs.cubeMatrix

/-! # `eq_cubeMatrix_iff`

Source: *The intermittent field*, `sections/01-statements.tex:31-54`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The characterization of `𝔹_{V,Q}` (equation (2.4)): for a nonempty bounded open `Q ⊆ z + □_s`,
`𝔹_{V,Q} ξ = ⨍_Q ∇F(V, ξ, 0; a_s)` (AZ's `cubeAverage … Q ξ`) for every `ξ`, and `𝔹_{V,Q}` is the
only such matrix. -/
theorem eq_cubeMatrix_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) (s : ℤ) (z : Vec d) (Q : Set (Vec d))
    (hQ : IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) (hQV : Q ⊆ cube z s)
    (ω : ℤ → ShellField d) (B : Mat d) :
    B = cubeMatrix hν s z Q ω ↔ ∀ ξ, matVecMul B ξ = cubeAverage hν s z ω Q ξ :=
  by exact IntermittentField.Provider.eq_cubeMatrix_iff hν s z Q hQ hQV ω B

end

end IntermittentField
