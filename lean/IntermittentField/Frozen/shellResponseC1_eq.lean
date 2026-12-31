module

import IntermittentField.Provider.shellResponseC1_eq
public import IntermittentField.Frozen.Defs.shellResponseC1

/-! # `shellResponseC1_eq`

Source: *The intermittent field*, `sections/01-statements.tex:412-414, sections/10-second.tex:59-72,
sections/10-second.tex:88-89`. -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Characterization of `shellResponseC1` (proved). -/
theorem shellResponseC1_eq [NeZero d] {F : Vec d → Vec d} {g : Vec d → ℝ}
    (h : IsShellResponseC1 F g) : shellResponseC1 F = g :=
  by exact IntermittentField.Provider.shellResponseC1_eq h

end

end IntermittentField
