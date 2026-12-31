module

public import AnomalousScaling.Frozen.Defs.innerMatrix
public import AnomalousScaling.Frozen.neZero_of_model

/-! # `meanInnerFactor` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The function `β` of Proposition 3.8: `β(t) = d⁻¹ tr E Q_{□₀} − 1`, the inner matrix of `□₀` computed with
`ν = t`. Proposition 3.8 states `E Q_{□_l} = (1 + β(ν 3^{−γl})) I` for all `l` and `ν > 0`. -/
def meanInnerFactor (M : ABKModel d) (t : Set.Ioi (0 : ℝ)) : ℝ :=
  haveI := neZero_of_model M
  (d : ℝ)⁻¹ * Matrix.trace (∫ ω, innerMatrix (ν := t.1) t.2 0 0 ω ∂M.P.toMeasure) - 1

end

end AnomalousScaling
