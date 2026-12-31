module

public import QuenchedIntermittency.Frozen.Defs.IsModelZeroShellLaw

/-! # `integratedCovariance`

Source: *Quenched intermittency*, `sections/01-statements.tex:403`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Definition 3.21(c) (`01-statements.tex:403`): the integrated covariance
`σ₀² = (2/(d(d−1))) ∫_{ℝ^d} E[tr(𝐣₀(z)ᵗ 𝐣₀(0))] dz` of a model zero-shell law `ρ` (for a model `M`,
`ρ = ShellField.zeroShellLaw M.P`). On this domain the inner expectations exist, vanish for
`|z| ≥ √d` and are integrable in `z` (Bs. Step D1, `integratedCovariance_spec`). -/
@[expose] def integratedCovariance (ρ : ProbabilityMeasure (ShellField d)) {cstar : ℝ}
    (_hρ : IsModelZeroShellLaw cstar ρ) : ℝ :=
  2 / ((d : ℝ) * ((d : ℝ) - 1)) *
    ∫ z, ∫ j, Matrix.trace ((j.val.1 z).transpose * j.val.1 0) ∂ρ.toMeasure

end

end QuenchedIntermittency
