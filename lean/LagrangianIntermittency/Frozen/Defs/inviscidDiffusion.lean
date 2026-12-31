module

public import LagrangianIntermittency.Frozen.Defs.IsInviscidLaw

/-! # `inviscidDiffusion`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:338`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The inviscid diffusion `x ↦ 𝖯^x_{ω,0}` with all shells (`01-statements.tex:338`): for
`ω ∈ Ω_reg` at which the inviscid limit exists, the limit law (unique, `inviscidDiffusion_eq`);
otherwise the law of the constant path at `x`. -/
@[expose] def inviscidDiffusion (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ω : ℤ → ShellField d) (x : Vec d) : PathLaw d :=
  by classical exact
    if hω : ω ∈ OmegaReg d γ then
      if h : ∃! L : Vec d → PathLaw d, IsInviscidLaw hd hγ ⟨ω, hω⟩ L then Classical.choose h x
      else ⟨Measure.dirac (ContinuousMap.const NNReal x), inferInstance⟩
    else ⟨Measure.dirac (ContinuousMap.const NNReal x), inferInstance⟩

end

end LagrangianIntermittency
