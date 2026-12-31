module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.startAverage

/-! # `quenchedLagMaxStructureFn`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `S^{L,*}_p(m,n;ξ,ω)`: `(𝖬*_{τ_n})^p` in place of `|𝖬_{τ_n}|^p` (`01-statements.tex:92`). -/
@[expose] def quenchedLagMaxStructureFn (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω) (cube 0 (m - 2)) fun w ↦
    pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω) (diffusiveTime M n).toNNReal w ^ p

end

end LagrangianIntermittency
