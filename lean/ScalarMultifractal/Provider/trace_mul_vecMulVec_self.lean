module

public import AnomalousScaling.Frozen.Defs.IsShellModel

/-! Proof of `ScalarMultifractal.trace_mul_vecMulVec_self` (`sections/01-setting.tex:11`). -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- `B ↦ tr(B ξξᵗ)` is the quadratic form `ξ·Bξ`. -/
theorem trace_mul_vecMulVec_self {d : ℕ} (B : Mat d) (ξ : Vec d) :
    ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp (AddMonoidHom.mulRight (Matrix.vecMulVec ξ ξ))) B =
      vecDot ξ (matVecMul B ξ) := by
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight,
    Matrix.traceAddMonoidHom_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, vecDot, matVecMul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end

end ScalarMultifractal.Provider
