module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion

/-! Proof of the theorem `LagrangianIntermittency.cutoffDiffusion_spec`
(`sections/01-statements.tex:74-76, sections/07-diffusion.tex:9-11`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem cutoffDiffusion_spec (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) :
    (∀ h : ω ∈ OmegaReg d γ,
      IsViscousPathFamily hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m h⟩ ν
          (cutoffDiffusion hd hγ ν m ω) ∧
        ∀ L : Vec d → PathLaw d,
          IsViscousPathFamily hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m h⟩ ν L →
            L = cutoffDiffusion hd hγ ν m ω) ∧
    (ω ∉ OmegaReg d γ → ∀ x : Vec d,
      cutoffDiffusion hd hγ ν m ω x = ⟨Measure.dirac (ContinuousMap.const NNReal x), inferInstance⟩) := by
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have hu := existsUniqueViscousPathFamily hd hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m h⟩ ν
    have heq : cutoffDiffusion hd hγ ν m ω = Classical.choose hu.exists := by
      funext x
      simp only [cutoffDiffusion, h, ↓reduceDIte]
    rw [heq]
    exact ⟨Classical.choose_spec hu.exists,
      fun L hL ↦ hu.unique hL (Classical.choose_spec hu.exists)⟩
  · simp only [cutoffDiffusion, h, ↓reduceDIte]
    rfl

end LagrangianIntermittency.Provider
