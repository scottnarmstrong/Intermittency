module

import LagrangianIntermittency.Provider.measurable_cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion

/-! # `measurable_cutoffDiffusion`

Source: *Lagrangian intermittency*, `sections/07-diffusion.tex:66-68`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Lemma 10.2, first sentence (07:67): the maps `(ω, x) ↦ 𝖯^x_ω` and `(ω, x) ↦ 𝖯^x_{−ω}` are
measurable kernels from `Ω × ℝ^d` to the path space (measurable into the Giry σ-algebra of
`Measure (C([0,∞);ℝ^d))`). The consequence for the integrands of `e.path.SL` is
`aemeasurable_quenchedLag`; the statements on laws along the path integrate general functionals of
the path against these kernels. -/
theorem measurable_cutoffDiffusion (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) :
    Measurable (fun q : (ℤ → ShellField d) × Vec d ↦
        (cutoffDiffusion hd hγ ν m q.1 q.2).toMeasure) ∧
    Measurable (fun q : (ℤ → ShellField d) × Vec d ↦
        (cutoffDiffusion hd hγ ν m (ShellField.negateSequence q.1) q.2).toMeasure) :=
  by exact LagrangianIntermittency.Provider.measurable_cutoffDiffusion hd hγ ν m

end

end LagrangianIntermittency
