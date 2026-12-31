module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure

/-! # `isFiniteMeasure_slopeEnergyMeasure`

Source: *The multifractal structure*, `sections/01-setting.tex:10-12`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `μ_ξ` (`slopeEnergyMeasure` of *Quenched intermittency*) of a realization is finite. -/
instance isFiniteMeasure_slopeEnergyMeasure
    (A : VectorMeasure (Vec d) (Mat d)) (ξ : Vec d) :
    IsFiniteMeasure (slopeEnergyMeasure ξ A) := by
  unfold slopeEnergyMeasure
  infer_instance

end

end ScalarMultifractal
