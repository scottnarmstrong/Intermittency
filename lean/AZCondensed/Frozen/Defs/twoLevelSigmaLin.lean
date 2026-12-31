module

public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.twoLevelFreshDifference

/-! # `twoLevelSigmaLin` (Section 7.1 and Section 3.7)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The matrix Σˡⁱⁿ, used for the nested cubes of Section 7.1. -/
def twoLevelSigmaLin (M : ABKModel d) (m L₁ c : ℤ) (z z' : Vec d) (ω : ℤ → ShellField d) : Mat d :=
  fun i j ↦ affineSlope z' c (twoLevelFreshDifference M m L₁ c z ω (Pi.single j 1)) i

end

end AZCondensed
