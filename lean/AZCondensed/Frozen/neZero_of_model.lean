module

import AZCondensed.Provider.neZero_of_model
public import Algsuperdiff.Section3.Disorder.Cstar

/-! # `neZero_of_model` (Section 2.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `d ≠ 0` for ABK's model (`d ≥ 2`); the solution operator needs it. -/
theorem neZero_of_model (M : ABKModel d) : NeZero d :=
  by exact AZCondensed.Provider.neZero_of_model M

end

end AZCondensed
