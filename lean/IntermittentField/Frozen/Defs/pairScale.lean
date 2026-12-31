module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # `pairScale`

Source: *The intermittent field*, `sections/01-statements.tex:58-68`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The pair scale `l_ij = min {m − 2, ⌈log₃ max {3^{n_i}, 3^{n_j}, |x_i − x_j|_∞}⌉}`
(equation (2.8), `e.height.pair`). On `Vec d = Fin d → ℝ` the norm `‖·‖` is the sup norm. -/
@[expose] def pairScale (m : ℤ) (xi xj : Vec d) (ni nj : ℤ) : ℤ :=
  min (m - 2) ⌈Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖)⌉

end

end IntermittentField
