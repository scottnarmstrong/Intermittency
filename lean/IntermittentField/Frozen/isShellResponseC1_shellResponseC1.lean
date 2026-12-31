module

import IntermittentField.Provider.isShellResponseC1_shellResponseC1
public import IntermittentField.Frozen.Defs.shellResponseC1

/-! # `isShellResponseC1_shellResponseC1`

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

/-- Characterization of `shellResponseC1` (proved): where a `C¹(D̄)` representative exists,
`shellResponseC1 F` is it. -/
theorem isShellResponseC1_shellResponseC1 [NeZero d] {F : Vec d → Vec d}
    (h : ∃ g, IsShellResponseC1 F g) : IsShellResponseC1 F (shellResponseC1 F) :=
  by exact IntermittentField.Provider.isShellResponseC1_shellResponseC1 h

end

end IntermittentField
