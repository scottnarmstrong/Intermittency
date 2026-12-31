module

public import AZCondensed.Frozen.Defs.haarO
public import AZCondensed.Frozen.Defs.normalization
public import AZCondensed.Frozen.Defs.cellMoment

/-! # `structureFunction` (Definition 3.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `𝒮_p(m)` of (3.1); used for `p ≥ 1`, `m ≥ n + 2`. -/
def structureFunction (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (normalization e' p)⁻¹ *
    ∫⁻ ω, ∫⁻ R, ENNReal.ofReal (cellMoment M n e e' p m R ω) ∂haarO d ∂M.P.toMeasure

end

end AZCondensed
