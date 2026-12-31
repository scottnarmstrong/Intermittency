module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel

/-! # `IsModelZeroShellLaw`

Source: *Quenched intermittency*, `sections/01-statements.tex:356`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The zero-shell marginal of a law in Definition 2.1, at one admissible intensity
(`01-statements.tex:356`: "for such a law, or for a law as in Definition 2.1 with shell `𝐣₀`").
`c* ∈ (0, 3/2]` and `ρ` is the law of `𝐣₀` for some model `M` with `IsShellModel M M.gamma c*` and
`IsRotationInvariant M`. This is the domain on which the source's analytic facts hold (Gaussian
tails of `𝖷`, Or. Step 1(i); the finite range and integrability of the covariance, Bs. Step D1). -/
@[expose] def IsModelZeroShellLaw (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d)) : Prop :=
  (0 < cstar ∧ cstar ≤ 3 / 2) ∧ ∃ M : ABKModel d, IsShellModel M M.gamma cstar ∧ IsRotationInvariant M ∧
    ShellField.zeroShellLaw M.P = ρ

end

end QuenchedIntermittency
