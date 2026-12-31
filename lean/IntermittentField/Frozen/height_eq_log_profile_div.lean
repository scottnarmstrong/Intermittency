module

import IntermittentField.Provider.height_eq_log_profile_div
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.profile

/-! # `height_eq_log_profile_div`

Source: *The intermittent field*, `sections/01-statements.tex:60`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The characterization of `H_m(l)` (`01-statements.tex:60`): `H_m(l) = log (S_m / S_{l+2})` for
`l ≤ m − 2`. -/
theorem height_eq_log_profile_div (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hcstar : 0 < cstar)
    {m l : ℤ} (hlm : l ≤ m - 2) :
    height ν γ cstar m l = Real.log (profile ν γ cstar m / profile ν γ cstar (l + 2)) :=
  by exact IntermittentField.Provider.height_eq_log_profile_div ν hγ hcstar hlm

end

end IntermittentField
