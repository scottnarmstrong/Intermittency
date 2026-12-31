module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.startAverage

/-! # `quenchedLagDissipationFn`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `D^L_p(m,n;ξ,ω)`: `A_{τ_n}^{p/2}` in place of `|𝖬_{τ_n}|^p` (`01-statements.tex:92`). -/
@[expose] def quenchedLagDissipationFn (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  haveI : NeZero d := ⟨by omega⟩
  startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω) (cube 0 (m - 2)) fun w ↦
    pathDissipation (cube 0 m) M.nu (solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
      ξ 0) (diffusiveTime M n).toNNReal w ^ (p / 2)

end

end LagrangianIntermittency
