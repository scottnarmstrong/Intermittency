module

public import Mathlib.Probability.Distributions.Uniform
public import IntermittentField.Frozen.Defs.Design

/-! # `Design.IsUniform`

Source: *The intermittent field*, `sections/01-statements.tex:491-510`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The design is uniform: `π` is the uniform measure on a finite set `𝔇` of tuples. -/
@[expose] def Design.IsUniform {r : ℕ} (D : Design d r) : Prop :=
  ∃ (S : Finset ((j : Fin r) → cellIndex d (D.slot j) D.ambient)) (hS : S.Nonempty),
    D.law = PMF.uniformOfFinset S hS

end

end IntermittentField
