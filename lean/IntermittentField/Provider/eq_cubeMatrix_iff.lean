module

public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.Basic.AverageMatrix
import IntermittentField.Common.MatrixOfColumns

/-! Proof of the theorem `IntermittentField.eq_cubeMatrix_iff` (`sections/01-statements.tex:31-54`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem eq_cubeMatrix_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) (s : ℤ) (z : Vec d) (Q : Set (Vec d))
    (hQ : IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) (hQV : Q ⊆ cube z s)
    (ω : ℤ → ShellField d) (B : Mat d) :
    B = cubeMatrix hν s z Q ω ↔ ∀ ξ, matVecMul B ξ = cubeAverage hν s z ω Q ξ :=
  eq_matrix_of_columns_iff _ _ _ _ Q hQ hQV B

end IntermittentField.Provider
