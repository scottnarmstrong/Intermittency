module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.freshPairMatrix

/-! # `pairObservationRemainder` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The pair remainder ρ, used for `n + 2 ≤ L ≤ m` and the nested cubes. -/
def pairObservationRemainder (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (x z : Vec d) (m L : ℤ) (y : Vec d) (ω : ℤ → ShellField d) : Vec d :=
  observationVector M n e' obs x m y ω -
    matVecMul (matTranspose (freshPairMatrix M x z m L ω)) (observationVector M n e' obs z L y ω)

end

end AZCondensed
