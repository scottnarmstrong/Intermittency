module

public import AZCondensed.Model.Induction.topTransportedRemainder

/-! # `topRemainderY` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The quantity Y in the Taylor remainder on the nested grids. -/
def topRemainderY (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (m L c : ℤ) (z z' y : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  Book.Ch02.vecNorm (topTransportedRemainder M n e' obs m L c z z' y ω) +
    Book.Ch02.vecNorm (pairObservationRemainder M n e' obs 0 z m L y ω)

end

end AZCondensed
