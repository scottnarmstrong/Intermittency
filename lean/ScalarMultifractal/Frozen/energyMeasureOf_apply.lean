module

import ScalarMultifractal.Provider.energyMeasureOf_apply
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
public import ScalarMultifractal.Frozen.traceMeasure_apply

/-! # `energyMeasureOf_apply`

Source: *The multifractal structure*, `sections/01-setting.tex:10-12`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

theorem energyMeasureOf_apply (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    {E : Set (Vec d)} (hE : MeasurableSet E) :
    energyMeasureOf s A hA E = energyCellMass s A E :=
  by exact ScalarMultifractal.Provider.energyMeasureOf_apply s hA hE

end

end ScalarMultifractal
