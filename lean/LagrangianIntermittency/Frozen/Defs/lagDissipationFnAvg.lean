module

public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn

/-! # `lagDissipationFnAvg`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `D^L_p(m,n)` (`01-statements.tex:89, 92`). -/
@[expose] def lagDissipationFnAvg (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  ∫⁻ ξ, lagDissipationFn M hd hγ p m n (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂sphereProb d

end

end LagrangianIntermittency
