module

public import AZCondensed.Frozen.Defs.topFreshProduct
public import AZCondensed.Frozen.Defs.observationVector

/-! # `topObservationA` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The vector a_y, used for `n + 2 ≤ c ≤ L ≤ m` on the nested grids. -/
def topObservationA (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n) (m L c : ℤ)
    (z z' y : Vec d) (ω : ℤ → ShellField d) : Vec d :=
  matVecMul (matTranspose (topFreshProduct M z z' m L c ω))
    (observationVector M n e' obs z' c y ω)

end

end AZCondensed
