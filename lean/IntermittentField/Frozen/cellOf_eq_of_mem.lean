module

import IntermittentField.Provider.cellOf_eq_of_mem
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf

/-! # `cellOf_eq_of_mem`

Source: *The intermittent field*, `sections/01-statements.tex:287`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The characterization of `cellOf`: if `x ∈ 3^n z + □_n`, then `cellOf n x = z`. -/
theorem cellOf_eq_of_mem {n : ℤ} {x : Vec d} {z : Fin d → ℤ} (hx : x ∈ cube (latticePt n z) n) :
    cellOf n x = z :=
  by exact IntermittentField.Provider.cellOf_eq_of_mem hx

end

end IntermittentField
