module

import IntermittentField.Provider.isProbabilityMeasure_designPairLaw
public import IntermittentField.Frozen.Defs.designPairLaw

/-! # `isProbabilityMeasure_designPairLaw`

Source: *The intermittent field*, `sections/01-statements.tex:503`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `designPairLaw` is a probability measure (non-vacuity of the hypothesis at `m₀` of
`tendsto_designPairLaw`). -/
theorem isProbabilityMeasure_designPairLaw {r : ℕ} (M : ABKModel d) (D : Design d r) (s : ℤ)
    (hs : D.ambient + 2 ≤ s) : IsProbabilityMeasure (designPairLaw M D s hs) :=
  by exact IntermittentField.Provider.isProbabilityMeasure_designPairLaw M D s hs

end

end IntermittentField
