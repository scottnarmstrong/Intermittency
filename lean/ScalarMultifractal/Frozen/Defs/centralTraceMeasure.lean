module

public import AnomalousScaling.Frozen.Defs.cube
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure

/-! # `centralTraceMeasure`

Source: *The multifractal structure*, `sections/01-setting.tex:10-12`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `μ_tr = τ|_{closure A_*}`, `A_* = □_{−2}` (e.setting.measures, `01-setting.tex:11`). The body is the
measure `τ` of `dimension_energyMeasure` (`rfl`). -/
@[expose] def centralTraceMeasure [NeZero d] (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) : Measure (Vec d) :=
  (traceMeasure A hA).restrict (closure (cube 0 (-2)))

end

end ScalarMultifractal
