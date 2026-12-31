module

import ScalarMultifractal.Provider.trace_mul_vecMulVec_self
public import AnomalousScaling.Frozen.Defs.IsShellModel

/-! # `trace_mul_vecMulVec_self`

Source: *The multifractal structure*, `sections/01-setting.tex:11`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- `B ↦ tr(B ξξᵗ)` is the quadratic form `ξ·Bξ`. -/
theorem trace_mul_vecMulVec_self {d : ℕ} (B : Mat d) (ξ : Vec d) :
    ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp (AddMonoidHom.mulRight (Matrix.vecMulVec ξ ξ))) B =
      vecDot ξ (matVecMul B ξ) :=
  by exact ScalarMultifractal.Provider.trace_mul_vecMulVec_self B ξ

end

end ScalarMultifractal
