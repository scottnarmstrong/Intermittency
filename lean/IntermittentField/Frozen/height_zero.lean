module

import IntermittentField.Provider.height_zero
public import IntermittentField.Frozen.Defs.height

/-! # `height_zero`

Source: *The intermittent field*, `sections/01-statements.tex:206-211`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Definition 3.2 (`01-statements.tex:208`): at `ν = 0`, `H_m(l) = γ (m − l − 2) log 3` for `l ≤ m − 2`. -/
theorem height_zero {γ cstar : ℝ} {m l : ℤ} (hl : l ≤ m - 2) :
    height 0 γ cstar m l = γ * (m - l - 2) * Real.log 3 :=
  by exact IntermittentField.Provider.height_zero hl

end

end IntermittentField
