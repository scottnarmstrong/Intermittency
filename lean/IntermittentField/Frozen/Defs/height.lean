module

public import AnomalousScaling.Frozen.Defs.tau

/-! # `height`

Source: *The intermittent field*, `sections/01-statements.tex:58-68`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The height `H_m(l)` (equation (2.7), `e.height.def`, `01-statements.tex:60`; used for
`l ≤ m − 2`): AZ's `τ_{l+2}(m − l − 2)`, `τ_l(g) = ½ log ((ϱ_l + 3^{2γg}) / (1 + ϱ_l))`. The
source's formula `log (S_m / S_{l+2})` is the characterization `height_eq_log_profile_div`. -/
@[expose] def height (ν γ cstar : ℝ) (m l : ℤ) : ℝ :=
  tau ν γ cstar (l + 2) (m - l - 2).toNat

end

end IntermittentField
