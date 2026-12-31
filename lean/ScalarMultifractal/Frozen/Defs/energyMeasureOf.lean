module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure

/-! # `energyMeasureOf`

Source: *The multifractal structure*, `sections/01-setting.tex:10-12`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

@[expose] def energyMeasureOf (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) : Measure (Vec d) :=
  match s with
  | none => traceMeasure A hA
  | some ξ => slopeEnergyMeasure ξ.1 A

end

end ScalarMultifractal
