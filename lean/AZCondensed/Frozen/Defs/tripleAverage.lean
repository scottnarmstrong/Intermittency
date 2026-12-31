module

public import AZCondensed.Frozen.Defs.latticeAverage

/-! # `tripleAverage` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The average over the three nested grids, used for `n + 2 ≤ c ≤ L ≤ m`. -/
def tripleAverage (n m L c : ℤ) (f : Vec d → Vec d → Vec d → ℝ) : ℝ :=
  latticeAverage 0 (L - 2) (m - 2) fun z ↦ latticeAverage z (c - 2) (L - 2) fun z' ↦
    latticeAverage z' n (c - 2) fun y ↦ f z z' y

end

end AZCondensed
