module

public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.twoLevelDifference

/-! # `twoLevelSigma` (Section 7.1 and Section 3.7)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The matrix Σ, used for the nested cubes of Section 7.1. -/
def twoLevelSigma (M : ABKModel d) (m L₁ c : ℤ) (z z' : Vec d) (ω : ℤ → ShellField d) : Mat d :=
  fun i j ↦ affineSlope z' c (twoLevelDifference M m L₁ z ω (Pi.single j 1)) i

end

end AZCondensed
