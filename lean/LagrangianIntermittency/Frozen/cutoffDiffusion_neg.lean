module

import LagrangianIntermittency.Provider.cutoffDiffusion_neg
public import AnomalousScaling.Frozen.Defs.coeffField
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion

/-! # `cutoffDiffusion_neg`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:503`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 4.4(a) (`01-statements.tex:503`): for `ω ∈ Ω_♮`, the sample `−ω` belongs to `Ω_♮`;
the family `(𝖯^x_ω)_x` is strong Markov; and the family `(𝖯^x_{−ω})_x` (SS Proposition 7.7 for
`(−ω)^{(m)}`, by `cutoffDiffusion_spec`) has the generator `∇·a_mᵗ∇`: up to a constant antisymmetric
matrix, `a_mᵗ` is `νI` plus SS's anchored stream of `(−ω)^{(m)}`. -/
theorem cutoffDiffusion_neg (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    ShellField.negateSequence ω ∈ OmegaReg d γ ∧
    (∃ K : SubMarkovKernelSemigroup (Vec d),
      IsStrongMarkovPathFamily (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω) K) ∧
    ∀ h : truncateShells m (ShellField.negateSequence ω) ∈ OmegaReg d γ,
      ∃ K : Mat d, K.transpose = -K ∧ ∀ x : Vec d,
        ((coeffField M.nu m ω).toFun x).transpose =
          M.nu • (1 : Mat d) + anchoredStream hγ ⟨truncateShells m (ShellField.negateSequence ω), h⟩ x
            + K :=
  by exact LagrangianIntermittency.Provider.cutoffDiffusion_neg hd hγ M m hω

end

end LagrangianIntermittency
