module

import LagrangianIntermittency.Provider.cutoffDiffusion_spec
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion

/-! # `cutoffDiffusion_spec`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:74-76, sections/07-diffusion.tex:9-11`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Characterization of `cutoffDiffusion` (Definition 2.4): on `Ω_♮` it is the unique family of
SS Proposition 7.7 for `ω^{(m)}`; off `Ω_♮` it is the constant path. -/
theorem cutoffDiffusion_spec (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) :
    (∀ h : ω ∈ OmegaReg d γ,
      IsViscousPathFamily hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m h⟩ ν
          (cutoffDiffusion hd hγ ν m ω) ∧
        ∀ L : Vec d → PathLaw d,
          IsViscousPathFamily hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m h⟩ ν L →
            L = cutoffDiffusion hd hγ ν m ω) ∧
    (ω ∉ OmegaReg d γ → ∀ x : Vec d,
      cutoffDiffusion hd hγ ν m ω x = ⟨Measure.dirac (ContinuousMap.const NNReal x), inferInstance⟩) :=
  by exact LagrangianIntermittency.Provider.cutoffDiffusion_spec hd hγ ν m ω

end

end LagrangianIntermittency
