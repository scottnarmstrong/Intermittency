module

import AZCondensed.Provider.matVecMul_twoLevelSigmaLin
import AZCondensed.Model.Solution.SlopeLinearity
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin

/-! # `matVecMul_twoLevelSigmaLin` (Section 7.1)

All-loadings characterization. -/

@[expose] public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise BigOperators

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The matrix acts on every loading by the corresponding affine-fit slope. -/
theorem matVecMul_twoLevelSigmaLin (M : ABKModel d) (m L₁ c : ℤ) (z z' : Vec d)
    (hS : cube z L₁ ⊆ cube 0 m) (hD : cube z' c ⊆ cube z L₁) (ω : ℤ → ShellField d) (ξ : Vec d) :
    matVecMul (twoLevelSigmaLin M m L₁ c z z' ω) ξ =
      affineSlope z' c (twoLevelFreshDifference M m L₁ c z ω ξ) :=
  by exact AZCondensed.Provider.matVecMul_twoLevelSigmaLin M m L₁ c z z' hS hD ω ξ

end

end AZCondensed
