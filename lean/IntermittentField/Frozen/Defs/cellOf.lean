module

public import AnomalousScaling.Frozen.Defs.cellAvg

/-! # `cellOf`

Source: *The intermittent field*, `sections/01-statements.tex:287`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The index `z` of the cell `3^n z + □_n` containing `x` (`01-statements.tex:287`):
`z_i = round (x_i / 3^n)`. For `x` on no cell boundary (almost every `x`) this is the only such cell
(`cellOf_eq_of_mem`). -/
@[expose] def cellOf (n : ℤ) (x : Vec d) : Fin d → ℤ := fun i ↦ round (x i / (3 : ℝ) ^ n)

end

end IntermittentField
