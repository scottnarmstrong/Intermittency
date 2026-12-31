module

public import LagrangianIntermittency.Frozen.Defs.quenchedLagStructureFn

/-! # `lagStructureFn`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `S^L_p(m,n;ξ) = E[S^L_p(m,n;ξ,·)]` (`01-statements.tex:89`). -/
@[expose] def lagStructureFn (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (p : ℝ) (m n : ℤ) (ξ : Vec d) : ℝ≥0∞ :=
  ∫⁻ ω, quenchedLagStructureFn M hd hγ p m n ξ ω ∂M.P.toMeasure

end

end LagrangianIntermittency
