module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.topMeanMoment
public import AZCondensed.Frozen.Defs.firstVariation

/-! # `taylorRemainder` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The signed Taylor remainder R₂. -/
def taylorRemainder (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n) (p : ℝ)
    (m L c : ℤ) : ℝ :=
  (observationMoment M n e' obs p m 0).toReal -
    topMeanMoment M n e' obs p m L c - firstVariation M n e' obs p m L c

end

end AZCondensed
