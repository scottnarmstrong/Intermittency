module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Model.Core.Structure

/-! # `cubeFaceAvg`

Source: *The intermittent field*, `sections/08-exponents.tex:325`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Average over `cube c n` of `f` with coordinate `a` frozen at the plane `x a = s`. -/
@[expose] def cubeFaceAvg (c : Vec d) (n : ℤ) (a : Fin d) (s : ℝ) (f : Vec d → ℝ) : ℝ :=
  volumeAverage (cube c n) fun x ↦ f (Function.update x a s)

end

end IntermittentField
