module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # `profile`

Source: *The intermittent field*, `sections/01-statements.tex:9-27`. -/

public section

open Filter
open scoped ENNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `S_l = (ν² + c* γ⁻¹ 3^{2γl})^{1/2}` for `ν ≥ 0` and real `l` (equation (2.2),
`e.model.profile`). `ϱ_l`, `h` and `A_d(p)` of the same display are AZ's `molecularRatio`,
`blockLength` and `growthExponent`. -/
@[expose] def profile (ν γ cstar l : ℝ) : ℝ :=
  Real.sqrt (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * l))

end

end IntermittentField
