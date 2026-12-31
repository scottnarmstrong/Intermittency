module

import IntermittentField.Provider.inviscidSolution_eq
public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `inviscidSolution_eq`

Source: *The intermittent field*, `sections/01-statements.tex:172-177`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Characterization of `inviscidSolution`: it is the inviscid limit wherever one exists. -/
theorem inviscidSolution_eq [NeZero d] {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    {u : Vec d → ℝ} (hu : IsInviscidLimit m ξ ω u) : inviscidSolution m ξ ω = u :=
  by exact IntermittentField.Provider.inviscidSolution_eq hu

end

end IntermittentField
