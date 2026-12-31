module

public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.startAverage

/-! # `lagExpect`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:360`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `𝔼[G]` for the joint law of §3.7 (`01-statements.tex:360`): the shells with the law of `M`, the
starting point `X_0` uniform in `□_{m−2}` and independent of them, and, given both, the path with
the law `𝖯^{X_0}_ω` (`01-statements.tex:75`), for a nonnegative functional `G(ω, X)` (a lower
integral; measurability: `measurable_cutoffDiffusion`). -/
@[expose] def lagExpect (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    (G : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω) (cube 0 (m - 2)) (G ω)
    ∂M.P.toMeasure

end

end LagrangianIntermittency
