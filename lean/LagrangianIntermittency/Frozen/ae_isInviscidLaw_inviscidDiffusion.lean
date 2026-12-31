module

import LagrangianIntermittency.Provider.ae_isInviscidLaw_inviscidDiffusion
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion

/-! # `ae_isInviscidLaw_inviscidDiffusion`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:338`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- SS Theorem 1.1 for `inviscidDiffusion` (`01-statements.tex:338`): there is `γ_SS ∈ (0, 1/32]`,
depending only on `d` and `c*`, such that for `γ ≤ γ_SS` and every law of the shells satisfying
(J0)–(J4) of SS Section 1.2, almost every sample is regular, the inviscid limit exists at it (so it
is `inviscidDiffusion`), and it is a strong Markov family with a Feller semigroup. -/
theorem ae_isInviscidLaw_inviscidDiffusion (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γSS : ℝ, 0 < γSS ∧ γSS ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∃ hω : ω ∈ OmegaReg d γ,
      IsInviscidLaw hd hγ ⟨ω, hω⟩ (inviscidDiffusion hd hγ ω) ∧
      ∃ K : SubMarkovKernelSemigroup (Vec d),
        IsStrongMarkovPathFamily (inviscidDiffusion hd hγ ω) K ∧ K.IsFellerKernelSemigroup :=
  by exact LagrangianIntermittency.Provider.ae_isInviscidLaw_inviscidDiffusion d hd cstar hcstar

end

end LagrangianIntermittency
