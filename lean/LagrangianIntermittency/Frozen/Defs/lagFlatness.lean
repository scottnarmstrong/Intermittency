module

public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg

/-! # `lagFlatness`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:204`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The flatness `F^L_p(m,n) = S^L_p(m,n) / S^L_2(m,n)^{p/2}` along the path
(`01-statements.tex:204`, `e.E.flatness`), in `ℝ≥0∞`. -/
@[expose] def lagFlatness (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  lagStructureFnAvg M hd hγ p m n / lagStructureFnAvg M hd hγ 2 m n ^ (p / 2)

end

end LagrangianIntermittency
