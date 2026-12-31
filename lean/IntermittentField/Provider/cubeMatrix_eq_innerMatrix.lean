module

public import AnomalousScaling.Frozen.Defs.innerMatrix
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.eq_innerMatrix_iff
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.eq_cubeMatrix_iff

/-! Proof of the theorem `IntermittentField.cubeMatrix_eq_innerMatrix` (`sections/01-statements.tex:31-54`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem cubeMatrix_eq_innerMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) :
    cubeMatrix hν l x (cube x (l - 2)) ω = innerMatrix hν l x ω :=
  (eq_innerMatrix_iff hν l x ω _).2 ((eq_cubeMatrix_iff _ _ _ _ (cube_isDomain x (l - 2))
    (cube_sub_two_subset x l) _ _).1 rfl)

end IntermittentField.Provider
