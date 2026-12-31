module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.totalVariation_apply_of_nonneg
public import ScalarMultifractal.Frozen.trace_mul_vecMulVec_self

/-! Proof of `ScalarMultifractal.slopeEnergyMeasure_apply` (`sections/01-setting.tex:11`). -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Characterization of the `slopeEnergyMeasure` (`01-setting.tex:11`): on a positive semidefinite realization,
`μ_ξ(E) = ξ·M(E)ξ` for every Borel set `E` (an algebraic identity valid for every vector, the source uses unit
vectors). -/
theorem slopeEnergyMeasure_apply {d : ℕ} {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (ξ : Vec d)
    {E : Set (Vec d)} (hE : MeasurableSet E) :
    slopeEnergyMeasure ξ A E = ENNReal.ofReal (vecDot ξ (matVecMul (A E) ξ)) := by
  unfold slopeEnergyMeasure
  rw [totalVariation_apply_of_nonneg _ (fun F hF ↦ ?_) hE]
  · exact congrArg ENNReal.ofReal (trace_mul_vecMulVec_self (A E) ξ)
  · change 0 ≤ ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp
      (AddMonoidHom.mulRight (Matrix.vecMulVec ξ ξ))) (A F)
    rw [trace_mul_vecMulVec_self]
    have := (hA F hF).dotProduct_mulVec_nonneg ξ
    simpa [vecDot, matVecMul, dotProduct, Matrix.mulVec] using this

end

end ScalarMultifractal.Provider
