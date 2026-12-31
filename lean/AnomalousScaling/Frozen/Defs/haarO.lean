module

public import AnomalousScaling.Frozen.Defs.instCompactSpaceOrthogonalGroup
public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # `haarO` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The Haar probability measure `dR` on `O(d)`. -/
def haarO (d : ℕ) : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
  Measure.haarMeasure ⊤

end

end AnomalousScaling
