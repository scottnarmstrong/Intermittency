module

import IntermittentField.Provider.cubeMatrix_eq_innerMatrix
public import AnomalousScaling.Frozen.Defs.innerMatrix
public import IntermittentField.Frozen.Defs.cubeMatrix

/-! # `cubeMatrix_eq_innerMatrix`

Source: *The intermittent field*, `sections/01-statements.tex:31-54`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Bridge: `𝔹_{x+□_l, x+□_{l−2}}` is AZ's inner matrix `Q_{x+□_l}`. -/
theorem cubeMatrix_eq_innerMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) :
    cubeMatrix hν l x (cube x (l - 2)) ω = innerMatrix hν l x ω :=
  by exact IntermittentField.Provider.cubeMatrix_eq_innerMatrix hν l x ω

end

end IntermittentField
