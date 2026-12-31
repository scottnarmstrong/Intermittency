module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.totalVariation_apply_of_nonneg

/-! Proof of `ScalarMultifractal.traceMeasure_apply` (`sections/01-setting.tex:11`). -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Characterization of `traceMeasure` (`01-setting.tex:11`): `τ(E) = tr M(E)` for every Borel set `E`. -/
theorem traceMeasure_apply {d : ℕ} {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {E : Set (Vec d)} (hE : MeasurableSet E) :
    traceMeasure A hA E = ENNReal.ofReal (Matrix.trace (A E)) := by
  unfold traceMeasure
  rw [totalVariation_apply_of_nonneg _ (fun F hF ↦ ?_) hE]
  · rfl
  · exact (hA F hF).trace_nonneg

end

end ScalarMultifractal.Provider
