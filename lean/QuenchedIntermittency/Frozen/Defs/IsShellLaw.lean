module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel

/-! # `IsShellLaw`

Source: *Quenched intermittency*, `sections/01-statements.tex:356`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- A law of the shell (Definition 3.18, `01-statements.tex:356`): the law `ρ` of a random field
`𝐣₀` such that, for every `γ ∈ (0, 1/4]`, the independent shells `𝐣_k` with the laws of
`3^{γk}𝐣₀(3^{−k}·)` form a law as in Definition 2.1: a model `M` with `IsShellModel M γ c*`,
`IsRotationInvariant M` and shell-zero law `ρ` (`IsShellModel` fixes the law of the sequence from
`ρ` and `γ`). This is the hypothesis written out in `no_separation_bounded_shells` (Corollary 3.12). -/
@[expose] def IsShellLaw (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d)) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∃ M : ABKModel d, IsShellModel M γ cstar ∧
    IsRotationInvariant M ∧ ShellField.zeroShellLaw M.P = ρ

end

end QuenchedIntermittency
