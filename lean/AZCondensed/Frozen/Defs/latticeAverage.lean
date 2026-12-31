module

public import AZCondensed.Frozen.Defs.cellIndex

/-! # `latticeAverage` (Definition 3.1 and Section 8.1)

 Arithmetic average over x + (3^n ℤ^d ∩ □_k). The translated grid equals the untranslated grid when x is a lattice
 centre. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

 /-- Arithmetic average over x + (3^n ℤ^d ∩ □_k). The translated grid equals the untranslated grid when x is a lattice
centre. -/
def latticeAverage (x : Vec d) (n k : ℤ) (f : Vec d → ℝ) : ℝ :=
  (∑ᶠ j ∈ cellIndex d n k, f (x + (3 : ℝ) ^ n • fun i ↦ (j i : ℝ))) /
    (cellIndex d n k).ncard

end

end AZCondensed
