module

import IntermittentField.Provider.designAverage_eq_integral_designLaw
public import IntermittentField.Frozen.Defs.designAverage
public import IntermittentField.Frozen.Defs.designLaw

/-! # `designAverage_eq_integral_designLaw`

Source: *The intermittent field*, `sections/01-statements.tex:503-506`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Bridge to `⟨f⟩_s` ((4.5)): `⟨f⟩_s = ∫ f d(designLaw)`, and `designLaw` is a probability measure. -/
theorem designAverage_eq_integral_designLaw {r : ℕ} (M : ABKModel d) (D : Design d r) (s : ℤ)
    (hs : D.ambient + 2 ≤ s) (f : (Fin r → Mat d) →ᵇ ℝ) :
    IsProbabilityMeasure (designLaw M D s hs) ∧
      designAverage M D s hs f = ∫ U, f U ∂designLaw M D s hs :=
  by exact IntermittentField.Provider.designAverage_eq_integral_designLaw M D s hs f

end

end IntermittentField
