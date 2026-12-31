module

import IntermittentField.Provider.cubeMatrix_zero_eq_volumeAverageMat
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.gradMatrix

/-! # `cubeMatrix_zero_eq_volumeAverageMat`

Source: *The intermittent field*, `sections/01-statements.tex:44`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Bridge (`01-statements.tex:44`): `𝔹_{□_m, Q} = ⨍_Q J_m`. -/
theorem cubeMatrix_zero_eq_volumeAverageMat [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ)
    (Q : Set (Vec d)) (ω : ℤ → ShellField d) :
    cubeMatrix hν m 0 Q ω = volumeAverageMat Q (gradMatrix hν m ω) :=
  by exact IntermittentField.Provider.cubeMatrix_zero_eq_volumeAverageMat hν m Q ω

end

end IntermittentField
