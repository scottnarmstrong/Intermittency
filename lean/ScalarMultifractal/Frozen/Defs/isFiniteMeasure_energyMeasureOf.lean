module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure

/-! # `isFiniteMeasure_energyMeasureOf`

Source: *The multifractal structure*, `sections/01-setting.tex:10-12`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

instance isFiniteMeasure_energyMeasureOf (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) : IsFiniteMeasure (energyMeasureOf s A hA) := by
  cases s <;> unfold energyMeasureOf <;> infer_instance

end

end ScalarMultifractal
