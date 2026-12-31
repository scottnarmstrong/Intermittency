module

public import AZCondensed.Frozen.Defs.freshSolutionFun
public import AZCondensed.Frozen.Defs.freshPairMatrix

/-! # `twoLevelFreshDifference` (Section 7.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The linear comparison Ξ, used for `c ≤ L₁ ≤ m` and `cube z L₁ ⊆ cube 0 m`. -/
def twoLevelFreshDifference (M : ABKModel d) (m L₁ c : ℤ) (z : Vec d) (ω : ℤ → ShellField d)
    (ξ : Vec d) : Vec d → ℝ := fun x ↦
  freshSolutionFun M 0 m (m - c).toNat ω ξ x - freshSolutionFun M z L₁ (L₁ - c).toNat ω ξ x -
    vecDot (matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ - ξ) x

end

end AZCondensed
