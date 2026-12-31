module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.latticeAverage

/-! # `observationTilt` (Section 8.3)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The weight Z, used for `n + 2 ≤ c` with positive finite denominator under the history condition. -/
def observationTilt (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n) (p : ℝ)
    (z' : Vec d) (c : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  latticeAverage z' n (c - 2) (fun y ↦
    Book.Ch02.vecNorm (observationVector M n e' obs z' c y ω) ^ p) /
      (observationMoment M n e' obs p c 0).toReal

end

end AZCondensed
