module

public import AZCondensed.Frozen.Defs.freshPairMatrix

/-! # `topFreshProduct` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The product P of fresh comparison matrices, used for the nested cubes. -/
def topFreshProduct (M : ABKModel d) (z z' : Vec d) (m L c : ℤ)
    (ω : ℤ → ShellField d) : Mat d :=
  freshPairMatrix M z z' L c ω * freshPairMatrix M 0 z m L ω

end

end AZCondensed
