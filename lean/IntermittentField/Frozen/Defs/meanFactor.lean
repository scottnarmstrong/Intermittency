module

public import AnomalousScaling.Frozen.Defs.betaAt

/-! # `meanFactor`

Source: *The intermittent field*, `sections/01-statements.tex:491-510`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `b_s`, the number with `E 𝔹_{□_s,□_{s−2}} = b_s I` (AZ Proposition 3.8: `b_s = 1 + β(ν 3^{−γs})`). -/
@[expose] def meanFactor (M : ABKModel d) (s : ℤ) : ℝ := 1 + betaAt M s

end

end IntermittentField
