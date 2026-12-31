module

public import AZCondensed.Frozen.Defs.tripleAverage
public import AZCondensed.Frozen.Defs.topObservationW

/-! # `topMeanIntegrand` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The integrand of ℳ on the nested grids. -/
def topMeanIntegrand (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n) (p : ℝ)
    (m L c : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  tripleAverage n m L c fun z _ y ↦ Book.Ch02.vecNorm (topObservationW M n e' obs m L z y ω) ^ p

end

end AZCondensed
