module

public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.freshPairMatrix

/-! # `threeScaleRemainderGrad` (Section 8.1 and Proposition 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The weak gradient of r[ξ], used on the innermost of the nested cubes. -/
def threeScaleRemainderGrad (M : ABKModel d) (m L c : ℤ) (z z' : Vec d) (ω : ℤ → ShellField d)
    (ξ : Vec d) : Vec d → Vec d :=
  harmonicCubeGrad M 0 m ω ξ -
    harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ) -
    harmonicCubeGrad M z' c ω (matVecMul (twoLevelSigma M m L c z z' ω) ξ)

end

end AZCondensed
