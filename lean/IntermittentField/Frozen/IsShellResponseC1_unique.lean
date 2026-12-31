module

import IntermittentField.Provider.IsShellResponseC1_unique
public import IntermittentField.Frozen.Defs.IsShellResponseC1

/-! # `IsShellResponseC1.unique`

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

/-- The `C¹(D̄)` representative is unique (proved; it makes `shellResponseC1` choice-independent). -/
theorem IsShellResponseC1.unique [NeZero d] {F : Vec d → Vec d} {g g' : Vec d → ℝ}
    (h : IsShellResponseC1 F g) (h' : IsShellResponseC1 F g') : g = g' :=
  by exact IntermittentField.Provider.IsShellResponseC1.unique h h'

end

end IntermittentField
