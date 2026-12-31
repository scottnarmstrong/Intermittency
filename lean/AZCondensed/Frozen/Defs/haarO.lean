module

public import AZCondensed.Frozen.Defs.instCompactSpaceOrthogonalGroup
public import Algsuperdiff.Section3.Disorder.Cstar
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # `haarO` (Definition 3.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The Haar probability measure `dR` on `O(d)`. -/
def haarO (d : ℕ) : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
  Measure.haarMeasure ⊤

end

end AZCondensed
