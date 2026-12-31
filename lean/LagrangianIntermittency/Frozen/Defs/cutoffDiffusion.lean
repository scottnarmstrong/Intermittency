module

public import SpontaneousStochasticity.Frozen.ExistsUniqueViscousPathFamily
public import LagrangianIntermittency.Frozen.truncateShells_mem_omegaReg

/-! # `cutoffDiffusion`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:74-76, sections/07-diffusion.tex:9-11`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The cutoff diffusion `𝖯^x_ω` (Definition 2.4, `01-statements.tex:75`): for `ω ∈ Ω_♮`, the law at `x` of SS's
unique viscous family (SS Proposition 7.7) of the truncated sample `ω^{(m)}` at viscosity `ν`; for `ω ∉ Ω_♮`, the law
of the constant path at `x`. -/
@[expose] def cutoffDiffusion (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) (x : Vec d) : PathLaw d :=
  by classical exact
    if h : ω ∈ OmegaReg d γ then
      Classical.choose (existsUniqueViscousPathFamily hd hγ
        ⟨truncateShells m ω, truncateShells_mem_omegaReg m h⟩ ν).exists x
    else ⟨Measure.dirac (ContinuousMap.const NNReal x), inferInstance⟩

end

end LagrangianIntermittency
