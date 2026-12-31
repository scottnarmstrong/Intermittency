module

public import AZCondensed.Frozen.Defs.twoLevelDifference
public import AZCondensed.Frozen.Defs.twoLevelSigma

/-! # `threeScaleRemainderFun` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The remainder r[ξ] on the innermost of the nested cubes. -/
def threeScaleRemainderFun (M : ABKModel d) (m L c : ℤ) (z z' : Vec d) (ω : ℤ → ShellField d)
    (ξ : Vec d) : Vec d → ℝ :=
  twoLevelDifference M m L z ω ξ -
    harmonicCubeFun M z' c ω (matVecMul (twoLevelSigma M m L c z z' ω) ξ)

end

end AZCondensed
