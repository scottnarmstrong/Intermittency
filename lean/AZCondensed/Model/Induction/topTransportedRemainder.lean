module

public import AZCondensed.Model.Induction.pairObservationRemainder

/-! # `topTransportedRemainder` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The transported remainder ρ̃ on the nested grids. -/
def topTransportedRemainder (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (m L c : ℤ) (z z' y : Vec d) (ω : ℤ → ShellField d) : Vec d :=
  matVecMul (matTranspose (freshPairMatrix M 0 z m L ω))
    (pairObservationRemainder M n e' obs z z' L c y ω)

end

end AZCondensed
