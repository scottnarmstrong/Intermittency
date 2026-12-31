module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # `traceMeasure`

Source: *The multifractal structure*, `sections/01-setting.tex:10-12`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `τ = tr M_γ` (e.setting.measures, `01-setting.tex:11`) of one realization `A = M_γ(ω)`, taking positive
semidefinite values (`hA`; *The intermittent field* Theorem 3.1(d), `isEnergyMeasure_properties`, almost
surely). The body is the subterm of `dimension_energyMeasure`: the total variation of the signed measure
`E ↦ tr A(E)`, which is that signed measure itself on this domain (`traceMeasure_apply`). -/
@[expose] def traceMeasure (A : VectorMeasure (Vec d) (Mat d))
    (_hA : ∀ E, MeasurableSet E → (A E).PosSemidef) : Measure (Vec d) :=
  SignedMeasure.totalVariation
    (A.mapRange (Matrix.traceAddMonoidHom (Fin d) ℝ) continuous_id.matrix_trace)

end

end ScalarMultifractal
