module

public import IntermittentField.Frozen.Defs.Design

/-! # `Design.HasMarginalConstant`

Source: *The intermittent field*, `sections/01-statements.tex:491-510`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The design has marginal constant `K` ((4.4), `e.blocks.marginal`). -/
@[expose] def Design.HasMarginalConstant {r : ℕ} (D : Design d r) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (j : Fin r) (Q : cellIndex d (D.slot j) D.ambient),
    D.law.toOuterMeasure {T | T j = Q} ≤
      ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (D.ambient - D.slot j))))

end

end IntermittentField
