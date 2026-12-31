module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import LagrangianIntermittency.Paths.Measurable.Kernel

/-! Proof of `LagrangianIntermittency.measurable_cutoffDiffusion` (Lemma 10.2, first sentence, 07:66–71): both
conjuncts are `Paths.measurable_cutoffDiffusion_omegaReg` and `Paths.measurable_cutoffDiffusion_neg`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem measurable_cutoffDiffusion (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) :
    Measurable (fun q : (ℤ → ShellField d) × Vec d ↦
        (cutoffDiffusion hd hγ ν m q.1 q.2).toMeasure) ∧
    Measurable (fun q : (ℤ → ShellField d) × Vec d ↦
        (cutoffDiffusion hd hγ ν m (ShellField.negateSequence q.1) q.2).toMeasure) :=
  ⟨Paths.measurable_cutoffDiffusion_omegaReg hd hγ ν m, Paths.measurable_cutoffDiffusion_neg hd hγ ν m⟩

end

end LagrangianIntermittency.Provider
