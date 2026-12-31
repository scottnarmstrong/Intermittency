module

public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.radialDisplacement

/-! # `incrementMoment`

Source: *The intermittent field*, `sections/01-statements.tex:468-471`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝓘_p(r; e, v)` (e.increments, `01-statements.tex:468–471`), the expectation of the spatial average over
`A_* = □_{−2}` of `|u⁰₀[e](x + r v) − u⁰₀[e](x)|^p`. The formula takes any `p ≥ 2`, a positive radius at most
`3^{−4}`, and two directions on the Euclidean unit sphere. The value is in `ℝ≥0∞`. -/
@[expose] def incrementMoment {d : ℕ} (M : ABKModel d) (p : ℝ) (_hp : 2 ≤ p)
    (r : ℝ) (_hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)))
    (e v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (inviscidIncrement M.shellPrefix.dimension p (zero_lt_two.trans_le _hp) e
    (radialDisplacement r _hr v) ω) ∂M.P.toMeasure

end

end IntermittentField
