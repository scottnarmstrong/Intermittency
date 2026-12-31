module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.gradMatrix

/-! Proof of the theorem `IntermittentField.cubeMatrix_zero_eq_volumeAverageMat` (`sections/01-statements.tex:44`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem cubeMatrix_zero_eq_volumeAverageMat [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ)
    (Q : Set (Vec d)) (ω : ℤ → ShellField d) :
    cubeMatrix hν m 0 Q ω = volumeAverageMat Q (gradMatrix hν m ω) := by
  ext i k
  rfl

end IntermittentField.Provider
