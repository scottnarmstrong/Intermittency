module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.freshPairMatrix

/-! # `twoLevelDifference` (Section 7.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The difference w_pc on the nested cube `cube z L₁ ⊆ cube 0 m`. -/
def twoLevelDifference (M : ABKModel d) (m L₁ : ℤ) (z : Vec d) (ω : ℤ → ShellField d)
    (ξ : Vec d) : Vec d → ℝ :=
  harmonicCubeFun M 0 m ω ξ -
    harmonicCubeFun M z L₁ ω (matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ)

end

end AZCondensed
