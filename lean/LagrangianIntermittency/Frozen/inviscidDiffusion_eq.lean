module

import LagrangianIntermittency.Provider.inviscidDiffusion_eq
public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion

/-! # `inviscidDiffusion_eq`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:338`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Characterization of `inviscidDiffusion` (deterministic): at a regular sample, every inviscid
limit is `inviscidDiffusion`. Lévy–Prokhorov limits are unique. -/
theorem inviscidDiffusion_eq (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {L : Vec d → PathLaw d}
    (hL : IsInviscidLaw hd hγ ⟨ω, hω⟩ L) : inviscidDiffusion hd hγ ω = L :=
  by exact LagrangianIntermittency.Provider.inviscidDiffusion_eq hd hγ hω hL

end

end LagrangianIntermittency
