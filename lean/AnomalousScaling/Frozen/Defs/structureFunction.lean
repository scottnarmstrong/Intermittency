module

public import AnomalousScaling.Frozen.Defs.normalization
public import AnomalousScaling.Frozen.Defs.cellMoment

/-! # `structureFunction` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The structure function `𝒮_p(m)` of `(1.4)`. -/
def structureFunction (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (normalization e' p)⁻¹ *
    ∫⁻ ω, ∫⁻ R, ENNReal.ofReal (cellMoment M n e e' p m R ω) ∂haarO d ∂M.P.toMeasure

end

end AnomalousScaling
