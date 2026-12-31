module

import ScalarMultifractal.Provider.traceMeasure_apply
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.totalVariation_apply_of_nonneg

/-! # `traceMeasure_apply`

Source: *The multifractal structure*, `sections/01-setting.tex:11`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Characterization of `traceMeasure` (`01-setting.tex:11`): `τ(E) = tr M(E)` for every Borel set
`E`. -/
theorem traceMeasure_apply {d : ℕ} {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {E : Set (Vec d)} (hE : MeasurableSet E) :
    traceMeasure A hA E = ENNReal.ofReal (Matrix.trace (A E)) :=
  by exact ScalarMultifractal.Provider.traceMeasure_apply hA hE

end

end ScalarMultifractal
