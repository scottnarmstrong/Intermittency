module

import LagrangianIntermittency.Provider.truncateShells_mem_omegaReg
public import SpontaneousStochasticity.Frozen.Defs.OmegaReg
public import LagrangianIntermittency.Frozen.Defs.truncateShells

/-! # `truncateShells_mem_omegaReg`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:74-76, sections/07-diffusion.tex:9-11`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `ω ∈ Ω_♮ ⇒ ω^{(m)} ∈ Ω_♮` (07:9; the bounds of `OmegaReg` are shell by shell). -/
theorem truncateShells_mem_omegaReg {γ : ℝ} (m : ℤ) {ω : ℤ → ShellField d}
    (hω : ω ∈ OmegaReg d γ) : truncateShells m ω ∈ OmegaReg d γ :=
  by exact LagrangianIntermittency.Provider.truncateShells_mem_omegaReg m hω

end

end LagrangianIntermittency
