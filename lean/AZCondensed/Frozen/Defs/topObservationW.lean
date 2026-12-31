module

public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.observationVector

/-! # `topObservationW` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The vector w_y, used for `n + 2 ≤ L ≤ m` on the nested grids. -/
def topObservationW (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n) (m L : ℤ)
    (z y : Vec d) (ω : ℤ → ShellField d) : Vec d :=
  matVecMul (matTranspose (freshPairMatrix M 0 z m L ω)) (observationVector M n e' obs z L y ω)

end

end AZCondensed
